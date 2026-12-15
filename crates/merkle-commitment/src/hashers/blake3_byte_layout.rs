//! Keyed BLAKE3 hashers: the separator is a key, not message bytes.
//!
//! Each layer gets one key, derived once from the bytes its vertices share:
//!
//! ```text
//! layer key        = BLAKE3-derive-key(CONTEXT, pid ‖ sid ‖ n ‖ level)
//! internal vertex  = BLAKE3-keyed(layer key, child_0 ‖ … ‖ child_{A-1} ‖ 0… ‖ index(7, LE) ‖ k)[..D]
//! leaf             = BLAKE3-keyed(layer key, symbol ‖ salt ‖ 0… ‖ index(7, LE) ‖ 1)[..D]
//! ```
//!
//! Every encoding is zero-padded to a whole number of 64-byte blocks with the
//! vertex index and the genuine child count `k` in its last 8 bytes, so each
//! digest is the standard keyed BLAKE3 hash of a fixed-length message,
//! truncated to `D` bytes. A binary vertex with digests of at most 28 bytes
//! fits one block: one compression per vertex, with the protocol, session,
//! message length, level, index and child count all bound.
//!
//! The hash is `ark-hashers`' own portable single-chunk BLAKE3. With the
//! `hardware` feature layers are hashed 16 vertices per SIMD call through
//! `ark-hardware` instead, with the same digests. Vertex indices must be
//! below 2^56.
//!
//! Threading: the range entry points (`hash_leaves_into`,
//! `hash_vertices_into`) always run on the calling thread, so a caller with
//! its own schedule keeps it. Whole-layer hashing (`hash_layer`, used by
//! `commit_*`) runs on the rayon pool when the `parallel` feature is on and
//! the hasher's `serial` field is false.
//!
//! Position binding needs collision resistance of the truncated keyed hash
//! under one key: about `4·D` bits (112 for `D = 28`).

use crate::tree::{Tree, TreeError};
use crate::{
    BasedLeafLayer, DirectLeafLayer, Floorplan, InternalLayerHasher, InternalRangeHasher,
    LeafLayerHasher, LeafRangeHasher, MinHashes, Separator,
};
use alloc::{vec, vec::Vec};
/// A layer's key, as [`layer_key`] derives it.
pub use ark_hashers::KeyedBlake3;

/// Separator length: 32-byte ids.
pub const SEPARATOR_LEN: usize = crate::separator_len_bytes(16);
/// The context string of the layer-key derivation.
pub const CONTEXT: &str = "ark-mc 2026-12-09 layer key";

/// The longest message a BLAKE3 tree accepts: the vertex index is written in
/// 7 bytes, and every index is below the message length.
pub const MAX_MESSAGE_LEN: u64 = 1 << 56;

fn max_message_len() -> usize {
    usize::try_from(MAX_MESSAGE_LEN).unwrap_or(usize::MAX)
}

const BLOCK: usize = 64;
const TAG: usize = 8;

/// The encoded length of `payload` bytes plus the tag, in whole blocks.
pub const fn encoded_len(payload: usize) -> usize {
    (payload + TAG).div_ceil(BLOCK) * BLOCK
}

/// The key of a layer.
pub fn layer_key(separator: &Separator<'_, SEPARATOR_LEN>) -> KeyedBlake3 {
    KeyedBlake3::derive(CONTEXT, separator.layer_bytes())
}

/// The tag as its eight bytes: the index in seven, then the count.
#[inline]
fn tag_bytes(index: usize, count: usize) -> [u8; TAG] {
    // Unreachable through a tree: these hashers report `MAX_MESSAGE_LEN` as
    // their limit, every tree constructor enforces it, and every index is
    // below the message length.
    let index = index as u64;
    assert!(index < 1 << 56, "vertex index exceeds 56 bits");
    (index | (count as u64 & 0xff) << 56).to_le_bytes()
}

/// Write the tag over the last eight bytes of an encoding.
#[inline]
fn write_tag(buf: &mut [u8], index: usize, count: usize) {
    let end = buf.len();
    buf[end - TAG..].copy_from_slice(&tag_bytes(index, count));
}

/// Vertices per task on the thread pool, and half the least layer worth splitting.
#[cfg(feature = "parallel")]
const TASK: usize = 512;

/// Hash encodings `first, first + 1, …` on the calling thread into slots of
/// `W >= D` bytes: `out[i][..D]` is the digest and `out[i][D..]` is zero (for
/// `W = D` the slot is the digest). `fill(i, buf)` writes every byte of
/// encoding `i` to `buf`; `S` encodings are staged at a time.
///
/// Each encoding is built where it is hashed. Building it elsewhere and
/// copying it in makes the copy read bytes that narrower stores have just
/// written, which the CPU cannot forward: measured at 45% of the time of a
/// parent layer.
fn hash_slots<const S: usize, const E: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    first: usize,
    out: &mut [[u8; W]],
    fill: &impl Fn(usize, &mut [u8; E]),
) {
    const {
        assert!(W >= D, "a slot holds at least the digest");
    }
    #[cfg(feature = "hardware")]
    let fast = ark_hardware::ark_hashers::blake3::KeyedBlake3::new(key);
    let mut staging = [[0u8; E]; S];
    for (batch, outs) in out.chunks_mut(S).enumerate() {
        let n = outs.len();
        for (lane, staged) in staging[..n].iter_mut().enumerate() {
            fill(first + batch * S + lane, staged);
        }
        #[cfg(feature = "hardware")]
        fast.compress_many_into_slots::<E, D, W>(&staging[..n], outs);
        #[cfg(not(feature = "hardware"))]
        {
            use ark_hashers::BatchCompression;
            let mut digests = [[0u8; D]; S];
            key.compress_many(&staging[..n], &mut digests[..n]);
            for (slot, digest) in outs.iter_mut().zip(&digests) {
                slot[..D].copy_from_slice(digest);
                slot[D..].fill(0);
            }
        }
    }
}

/// [`hash_slots`], staging 16 encodings at a time, or 4 for a handful of
/// outputs (a verifier's layer), which does not pay for clearing more.
fn hash_serial<const E: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    first: usize,
    out: &mut [[u8; W]],
    fill: &impl Fn(usize, &mut [u8; E]),
) {
    if out.len() <= 4 {
        hash_slots::<4, E, D, W>(key, first, out, fill);
    } else {
        hash_slots::<16, E, D, W>(key, first, out, fill);
    }
}

/// Hash encodings `0, 1, …` into `out`, as [`hash_slots`]: on the thread
/// pool when `parallel` and the layer is worth splitting.
#[allow(unused_variables)]
fn hash_all<const E: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    out: &mut [[u8; W]],
    parallel: bool,
    fill: impl Fn(usize, &mut [u8; E]) + Sync,
) {
    #[cfg(feature = "parallel")]
    if parallel && out.len() >= 2 * TASK {
        use rayon::prelude::*;
        out.par_chunks_mut(TASK)
            .enumerate()
            .for_each(|(task, outs)| hash_serial::<E, D, W>(key, task * TASK, outs, &fill));
        return;
    }
    hash_serial::<E, D, W>(key, 0, out, &fill);
}

/// Internal vertices of `ARITY` children with `D`-byte digests;
/// `ENCODED = encoded_len(ARITY * D)`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Blake3Node<const ARITY: usize, const D: usize, const ENCODED: usize> {
    /// Hash whole layers on the calling thread even with the `parallel` feature.
    pub serial: bool,
}

impl<const ARITY: usize, const D: usize, const ENCODED: usize> Blake3Node<ARITY, D, ENCODED> {
    fn vertices(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; D]],
        out: &mut [[u8; D]],
        parallel: bool,
    ) {
        self.vertices_keyed(&layer_key(separator), separator, children, out, parallel);
    }

    /// Vertices from children kept in slots of `W >= D` bytes, into such
    /// slots (`W = D`: plain digests).
    fn vertex_slots<const W: usize>(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; W]],
        out: &mut [[u8; W]],
        parallel: bool,
    ) {
        const {
            assert!(
                ARITY >= 1 && ARITY <= 255,
                "the count byte holds at most 255 children"
            );
            assert!(
                ENCODED == encoded_len(ARITY * D),
                "ENCODED must be encoded_len(ARITY * D)"
            );
            assert!(W >= D, "a slot holds at least the digest");
        }
        assert_eq!(out.len(), children.len().div_ceil(ARITY));
        // Every vertex but possibly the last has all `ARITY` children: its
        // block is built with fixed-size copies.
        let (groups, rest) = children.as_chunks::<ARITY>();
        let (whole, last) = out.split_at_mut(groups.len());
        hash_all::<ENCODED, D, W>(key, whole, parallel, |vertex, buf| {
            for (place, child) in buf.as_chunks_mut::<D>().0.iter_mut().zip(&groups[vertex]) {
                place.copy_from_slice(&child[..D]);
            }
            buf[ARITY * D..ENCODED - TAG].fill(0);
            write_tag(buf, separator.index(vertex), ARITY);
        });
        hash_all::<ENCODED, D, W>(key, last, false, |_, buf| {
            for (place, child) in buf.as_chunks_mut::<D>().0.iter_mut().zip(rest) {
                place.copy_from_slice(&child[..D]);
            }
            buf[rest.len() * D..ENCODED - TAG].fill(0);
            write_tag(buf, separator.index(groups.len()), rest.len());
        });
    }

    fn vertices_keyed(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; D]],
        out: &mut [[u8; D]],
        parallel: bool,
    ) {
        self.vertex_slots::<D>(key, separator, children, out, parallel);
    }
}

impl<const ARITY: usize, const D: usize, const ENCODED: usize> Blake3Node<ARITY, D, ENCODED> {
    /// As [`InternalRangeHasher::hash_vertices_into`], with the layer's key
    /// supplied: `key` must be [`layer_key`] of `separator`. A caller that
    /// hashes a layer in many small runs derives the key once.
    pub fn hash_vertices_into_keyed(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; D]],
        out: &mut [[u8; D]],
    ) {
        self.vertices_keyed(key, separator, children, out, false);
    }

    /// As [`Self::hash_vertices_into_keyed`], on digests kept in slots of
    /// `W >= D` bytes, read and written where they are: a child's digest is
    /// the first `D` bytes of its slot (the rest is not read), and
    /// `out[v][..D]` is the vertex digest with `out[v][D..]` zero. The
    /// digests are those of [`InternalRangeHasher::hash_vertices_into`].
    pub fn hash_vertex_slots_into_keyed<const W: usize>(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; W]],
        out: &mut [[u8; W]],
    ) {
        self.vertex_slots::<W>(key, separator, children, out, false);
    }
}

impl<const ARITY: usize, const D: usize, const ENCODED: usize> InternalRangeHasher<SEPARATOR_LEN>
    for Blake3Node<ARITY, D, ENCODED>
{
    type Child = [u8; D];
    type Digest = [u8; D];

    fn hash_vertices_into(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; D]],
        out: &mut [[u8; D]],
    ) {
        self.vertices(separator, children, out, false);
    }
}

impl<const ARITY: usize, const D: usize, const ENCODED: usize> InternalLayerHasher<SEPARATOR_LEN>
    for Blake3Node<ARITY, D, ENCODED>
{
    type Input = [[u8; D]];
    type Output = Vec<[u8; D]>;

    fn arity(&self) -> usize {
        ARITY
    }

    fn max_message_len(&self) -> usize {
        max_message_len()
    }

    fn hash_layer(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        input: &[[u8; D]],
    ) -> Vec<[u8; D]> {
        let mut out = vec![[0u8; D]; input.len().div_ceil(ARITY)];
        self.vertices(separator, input, &mut out, !self.serial);
        out
    }
}

/// Leaves of `SYMBOL` bytes with `SALT`-byte salts and `D`-byte digests;
/// `ENCODED = encoded_len(SYMBOL + SALT)`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Blake3Leaf<const SYMBOL: usize, const SALT: usize, const D: usize, const ENCODED: usize>
{
    /// Hash whole layers on the calling thread even with the `parallel` feature.
    pub serial: bool,
}

impl<const SYMBOL: usize, const SALT: usize, const D: usize, const ENCODED: usize>
    Blake3Leaf<SYMBOL, SALT, D, ENCODED>
{
    fn leaves(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [[u8; D]],
        parallel: bool,
    ) {
        self.leaves_keyed(
            &layer_key(separator),
            separator,
            symbols,
            salts,
            out,
            parallel,
        );
    }

    fn leaves_keyed(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [[u8; D]],
        parallel: bool,
    ) {
        self.staged_leaves::<D>(key, separator, symbols, salts, out, parallel);
    }

    /// Leaves from their assembled encodings, into slots of `W >= D` bytes.
    fn staged_leaves<const W: usize>(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [[u8; W]],
        parallel: bool,
    ) {
        const {
            assert!(
                ENCODED == encoded_len(SYMBOL + SALT),
                "ENCODED must be encoded_len(SYMBOL + SALT)"
            );
            assert!(
                ENCODED <= 1024,
                "a leaf is one BLAKE3 chunk: SYMBOL + SALT + 8 is at most 1024 bytes; hash a longer row first and commit to its digest"
            );
            assert!(W >= D, "a slot holds at least the digest");
        }
        assert!(symbols.len() == out.len() && salts.len() == out.len());
        hash_all::<ENCODED, D, W>(key, out, parallel, |leaf, buf| {
            buf[..SYMBOL].copy_from_slice(&symbols[leaf]);
            buf[SYMBOL..SYMBOL + SALT].copy_from_slice(&salts[leaf]);
            buf[SYMBOL + SALT..ENCODED - TAG].fill(0);
            write_tag(buf, separator.index(leaf), 1);
        });
    }

    /// As [`LeafRangeHasher::hash_leaves_into`], with the layer's key
    /// supplied: `key` must be [`layer_key`] of `separator`. A caller that
    /// hashes the leaves in many small runs derives the key once.
    pub fn hash_leaves_into_keyed(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [[u8; D]],
    ) {
        self.leaves_keyed(key, separator, symbols, salts, out, false);
    }

    /// As [`Self::hash_leaves_into_keyed`], into slots of `W >= D` bytes:
    /// `out[i][..D]` is the leaf digest and `out[i][D..]` is zero. The
    /// digests are those of [`LeafRangeHasher::hash_leaves_into`].
    ///
    /// With the `hardware` feature on a CPU with AVX-512, a symbol of whole
    /// 64-byte blocks whose salt and tag fit one more block is hashed where
    /// it lies, without being copied into its encoding. That pays when the
    /// symbols are already in cache, as in a prover that hashes each row
    /// right after computing it.
    pub fn hash_leaf_slots_into_keyed<const W: usize>(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [[u8; W]],
    ) {
        assert!(symbols.len() == out.len() && salts.len() == out.len());
        #[cfg(feature = "hardware")]
        if SYMBOL.is_multiple_of(BLOCK)
            && SYMBOL >= BLOCK
            && ENCODED == SYMBOL + BLOCK
            && ark_hardware::ark_hashers::blake3::KeyedBlake3::finishes_rows_wide()
        {
            let fast = ark_hardware::ark_hashers::blake3::KeyedBlake3::new(key);
            fast.compress_rows_with_tail::<SYMBOL, SALT, D, W>(
                symbols,
                salts,
                |leaf| tag_bytes(separator.index(leaf), 1),
                out,
            );
            return;
        }
        self.staged_leaves::<W>(key, separator, symbols, salts, out, false);
    }
}

impl<const SYMBOL: usize, const SALT: usize, const D: usize, const ENCODED: usize>
    LeafRangeHasher<SEPARATOR_LEN> for Blake3Leaf<SYMBOL, SALT, D, ENCODED>
{
    type Symbol = [u8; SYMBOL];
    type Digest = [u8; D];

    fn hash_leaves_into(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [[u8; D]],
    ) {
        self.leaves(separator, symbols, salts, out, false);
    }
}

impl<const SYMBOL: usize, const SALT: usize, const D: usize, const ENCODED: usize>
    LeafLayerHasher<SEPARATOR_LEN> for Blake3Leaf<SYMBOL, SALT, D, ENCODED>
{
    type InputLayer = Vec<[u8; SYMBOL]>;
    type OutputLayer = Vec<[u8; D]>;
    type Salt = [u8; SALT];

    fn max_message_len(&self) -> usize {
        max_message_len()
    }

    fn hash_layer(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        input: &Vec<[u8; SYMBOL]>,
        salts: &[[u8; SALT]],
    ) -> Vec<[u8; D]> {
        let len = input.len().min(salts.len());
        let mut out = vec![[0u8; D]; len];
        self.leaves(
            separator,
            &input[..len],
            &salts[..len],
            &mut out,
            !self.serial,
        );
        out
    }
}

pub use super::{Arity, Rows};

/// 28-byte digests: a binary vertex is one compression.
/// Why rows of a given shape have no leaf encoding, or do not match the
/// buffers passed with them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowShapeError {
    /// `row_len + salt_len + 8` exceeds one BLAKE3 chunk (1024 bytes), or
    /// `row_len` is zero.
    RowLength { row_len: usize, salt_len: usize },
    /// `rows` is not `row_len` bytes per output, or `salts` is not
    /// `salt_len` bytes per output.
    BufferLength,
}

impl core::fmt::Display for RowShapeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::RowLength { row_len, salt_len } => write!(
                f,
                "a leaf is one BLAKE3 chunk: a row of {row_len} bytes with a salt of {salt_len} needs \
                 {} bytes and at most 1024 fit (and a row has at least one byte); hash a longer row first \
                 and commit to its digest",
                row_len.saturating_add(*salt_len).saturating_add(TAG)
            ),
            Self::BufferLength => f.write_str(
                "`rows` must hold `row_len` bytes and `salts` `salt_len` bytes for each output slot",
            ),
        }
    }
}

impl core::error::Error for RowShapeError {}

/// Leaves of rows whose length is known only at run time, into slots of
/// `W >= D` bytes: row `i` is `rows[i * row_len..][..row_len]`, its salt is
/// `salts[i * salt_len..][..salt_len]` (`salt_len = 0`: unsalted), and
/// `out[i][..D]` is the leaf digest with `out[i][D..]` zero.
///
/// The digests are those of [`Blake3Leaf`]`<row_len, salt_len, D, _>` under
/// the same separator, so a tree built from them opens and verifies with
/// that leaf type. `key` must be [`layer_key`] of `separator`. Runs on the
/// calling thread; call it per block from your own threads.
///
/// This is the entry for a prover whose row width is a parameter: it selects
/// the route [`Blake3Leaf::hash_leaf_slots_into_keyed`] would take (rows of
/// whole 64-byte blocks with a salt of 0, 16 or 32 bytes are hashed where
/// they lie on AVX-512 with the `hardware` feature).
pub fn hash_row_leaves_into_slots<const D: usize, const W: usize>(
    key: &KeyedBlake3,
    separator: &Separator<'_, SEPARATOR_LEN>,
    rows: &[u8],
    row_len: usize,
    salts: &[u8],
    salt_len: usize,
    out: &mut [[u8; W]],
) -> Result<(), RowShapeError> {
    row_leaves::<D, W>(key, separator, rows, row_len, salts, salt_len, out, false)
}

/// [`hash_row_leaves_into_slots`], on the thread pool when `parallel` (with
/// the `parallel` feature) and the layer is worth splitting.
#[allow(clippy::too_many_arguments)]
fn row_leaves<const D: usize, const W: usize>(
    key: &KeyedBlake3,
    separator: &Separator<'_, SEPARATOR_LEN>,
    rows: &[u8],
    row_len: usize,
    salts: &[u8],
    salt_len: usize,
    out: &mut [[u8; W]],
    parallel: bool,
) -> Result<(), RowShapeError> {
    const {
        assert!(
            D >= 1 && D <= 32 && W >= D,
            "a slot holds at least the digest"
        );
    }
    let payload = row_len.saturating_add(salt_len);
    if row_len == 0 || payload > 1024 - TAG {
        return Err(RowShapeError::RowLength { row_len, salt_len });
    }
    if rows.len() != row_len * out.len() || salts.len() != salt_len * out.len() {
        return Err(RowShapeError::BufferLength);
    }
    let encoded = encoded_len(payload);
    #[cfg(feature = "hardware")]
    if row_len.is_multiple_of(BLOCK)
        && encoded == row_len + BLOCK
        && ark_hardware::ark_hashers::blake3::KeyedBlake3::finishes_rows_wide()
    {
        // One instance per row length in blocks and per common salt length.
        macro_rules! in_place {
            ($($blocks:literal)*) => {
                match (row_len / BLOCK, salt_len) {
                    $(
                        ($blocks, 0) => return Ok(rows_in_place::<{ $blocks * BLOCK }, 0, D, W>(key, separator, rows, salts, out, parallel)),
                        ($blocks, 16) => return Ok(rows_in_place::<{ $blocks * BLOCK }, 16, D, W>(key, separator, rows, salts, out, parallel)),
                        ($blocks, 32) => return Ok(rows_in_place::<{ $blocks * BLOCK }, 32, D, W>(key, separator, rows, salts, out, parallel)),
                    )*
                    _ => {}
                }
            };
        }
        in_place!(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
    }
    // One instance per encoded length in blocks.
    macro_rules! staged {
        ($($blocks:literal)*) => {
            match encoded / BLOCK {
                $(
                    $blocks => hash_all::<{ $blocks * BLOCK }, D, W>(key, out, parallel, |leaf, buf| {
                        buf[..row_len].copy_from_slice(&rows[leaf * row_len..][..row_len]);
                        buf[row_len..payload].copy_from_slice(&salts[leaf * salt_len..][..salt_len]);
                        buf[payload..$blocks * BLOCK - TAG].fill(0);
                        write_tag(buf, separator.index(leaf), 1);
                    }),
                )*
                _ => return Err(RowShapeError::RowLength { row_len, salt_len }),
            }
        };
    }
    staged!(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16);
    Ok(())
}

/// Rows of `S` bytes with salts of `H`, as byte slices, hashed where they lie.
#[cfg(feature = "hardware")]
fn rows_in_place<const S: usize, const H: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    separator: &Separator<'_, SEPARATOR_LEN>,
    rows: &[u8],
    salts: &[u8],
    out: &mut [[u8; W]],
    parallel: bool,
) {
    #[cfg(feature = "parallel")]
    if parallel && out.len() >= 2 * TASK {
        use rayon::prelude::*;
        out.par_chunks_mut(TASK)
            .enumerate()
            .for_each(|(task, outs)| {
                let first = task * TASK;
                rows_in_place_from::<S, H, D, W>(
                    key,
                    separator,
                    first,
                    &rows[first * S..][..outs.len() * S],
                    &salts[first * H..][..outs.len() * H],
                    outs,
                );
            });
        return;
    }
    let _ = parallel;
    rows_in_place_from::<S, H, D, W>(key, separator, 0, rows, salts, out);
}

/// [`rows_in_place`] on the calling thread, for the rows at positions
/// `first, first + 1, …` of the separator.
#[cfg(feature = "hardware")]
fn rows_in_place_from<const S: usize, const H: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    separator: &Separator<'_, SEPARATOR_LEN>,
    first: usize,
    rows: &[u8],
    salts: &[u8],
    out: &mut [[u8; W]],
) {
    let fast = ark_hardware::ark_hashers::blake3::KeyedBlake3::new(key);
    // `as_chunks` refuses a chunk length of zero: unsalted rows get a
    // slice of empty salts, which allocates nothing.
    let none = if H == 0 {
        vec![[0u8; H]; out.len()]
    } else {
        Vec::new()
    };
    let heads = if H == 0 {
        &none[..]
    } else {
        salts.as_chunks::<H>().0
    };
    fast.compress_rows_with_tail::<S, H, D, W>(
        rows.as_chunks::<S>().0,
        heads,
        |leaf| tag_bytes(separator.index(first + leaf), 1),
        out,
    );
}

pub type Digest28 = [u8; 28];
pub type Binary28 = Blake3Node<2, 28, 64>;
pub type Quaternary28 = Blake3Node<4, 28, 128>;
pub type Octal28 = Blake3Node<8, 28, 256>;

crate::layer_collections! {
    #[derive(Clone, Copy, Debug, Default)]
    pub mod collection28<SEPARATOR_LEN> {
        alphabets { Digests: [u8; 28] }
        hashers { binary: Binary28, quaternary: Quaternary28, octal: Octal28 }
        adapters {}
    }
}

impl From<collection28::Layer> for Vec<Digest28> {
    fn from(layer: collection28::Layer) -> Self {
        let collection28::Layer::Digests(values) = layer;
        values
    }
}

fn hasher_key(arity: Arity) -> collection28::HasherKey {
    match arity {
        Arity::Two => collection28::HasherKey::binary,
        Arity::Four => collection28::HasherKey::quaternary,
        Arity::Eight => collection28::HasherKey::octal,
    }
}

/// Non-hiding: a uniform keyed-BLAKE3 tree directly over 28-byte symbols,
/// with no salts. Owns everything a [`Tree`] borrows.
#[derive(Clone, Debug)]
pub struct Blake3Config {
    collection: collection28::Collection,
    floorplan: Floorplan<collection28::AdapterKey, collection28::HasherKey>,
    protocol_id: [u8; 32],
    session_id: [u8; 32],
    cap_width: usize,
}

/// The tree a [`Blake3Config`] configures.
pub type Blake3Tree<'a> =
    Tree<'a, SEPARATOR_LEN, collection28::Collection, DirectLeafLayer<Vec<Digest28>>, MinHashes>;

impl Blake3Config {
    /// `depth` levels of the given arity under a cap of up to `cap_width`
    /// digests: up to `cap_width * arity^depth` symbols.
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self {
            collection: collection28::Collection::default(),
            floorplan: Floorplan::new(vec![
                (collection28::AdapterKey::Identity, hasher_key(arity));
                depth
            ]),
            protocol_id: *protocol_id,
            session_id: *session_id,
            cap_width,
        }
    }

    /// Preset: keyed BLAKE3 at every level, arity 2, non-hiding. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Two, depth, cap_width)
    }

    /// Preset: keyed BLAKE3 at every level, arity 8, non-hiding. Fewest hashes to commit.
    pub fn arity8(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Eight, depth, cap_width)
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Blake3Tree<'_>, TreeError> {
        let prefix = Separator::prefix(&self.protocol_id, &self.session_id)
            .ok_or(TreeError::SeparatorLength)?;
        Ok(Tree::direct(
            self.cap_width,
            &self.collection,
            &self.floorplan,
            MinHashes,
            prefix,
        )?
        .with_max_message_len(max_message_len()))
    }
}

/// Based: a uniform keyed-BLAKE3 tree of 28-byte digests over `SYMBOL`-byte
/// symbols, each hashed by the leaf hasher `L` (a [`Blake3Leaf`] at `D = 28`)
/// with the salt the caller passes to `commit_based`. It hides nothing by
/// itself; for hiding use [`Blake3HidingConfig`], which samples the salts.
#[derive(Clone, Debug)]
pub struct Blake3BasedConfig<L, const SYMBOL: usize> {
    collection: collection28::Collection,
    floorplan: Floorplan<collection28::AdapterKey, collection28::HasherKey>,
    leaf: L,
    adapter: Rows<SYMBOL>,
    protocol_id: [u8; 32],
    session_id: [u8; 32],
    cap_width: usize,
}

/// The tree a [`Blake3BasedConfig`] configures.
pub type Blake3BasedTree<'a, L, const SYMBOL: usize> = Tree<
    'a,
    SEPARATOR_LEN,
    collection28::Collection,
    BasedLeafLayer<'a, Rows<SYMBOL>, L>,
    MinHashes,
>;

impl<L, const SYMBOL: usize> Blake3BasedConfig<L, SYMBOL>
where
    L: LeafLayerHasher<SEPARATOR_LEN, InputLayer = Vec<[u8; SYMBOL]>, OutputLayer = Vec<Digest28>>,
{
    /// `depth` levels of the given arity above the leaf layer, under a cap of
    /// at most `cap_width` digests: up to `cap_width * arity^depth` symbols.
    /// `serial` keeps every hash on the calling thread.
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
        leaf: L,
        serial: bool,
    ) -> Self {
        let hasher = hasher_key(arity);
        Self {
            collection: collection28::Collection::new(
                Blake3Node { serial },
                Blake3Node { serial },
                Blake3Node { serial },
            ),
            floorplan: Floorplan::new(vec![(collection28::AdapterKey::Identity, hasher); depth]),
            leaf,
            adapter: Rows,
            protocol_id: *protocol_id,
            session_id: *session_id,
            cap_width,
        }
    }

    /// Preset: keyed BLAKE3 at every level, arity 2. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
        leaf: L,
    ) -> Self {
        Self::new(
            protocol_id,
            session_id,
            Arity::Two,
            depth,
            cap_width,
            leaf,
            false,
        )
    }

    /// Preset: keyed BLAKE3 at every level, arity 8. Fewest hashes to commit.
    pub fn arity8(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
        leaf: L,
    ) -> Self {
        Self::new(
            protocol_id,
            session_id,
            Arity::Eight,
            depth,
            cap_width,
            leaf,
            false,
        )
    }

    /// The internal hasher of binary levels, for callers that hash bottom
    /// levels themselves before [`Tree::commit_leaf_digests_above`].
    pub fn binary(&self) -> &Binary28 {
        self.collection.binary()
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Blake3BasedTree<'_, L, SYMBOL>, TreeError> {
        let prefix = Separator::prefix(&self.protocol_id, &self.session_id)
            .ok_or(TreeError::SeparatorLength)?;
        Ok(Tree::based(
            &self.adapter,
            self.cap_width,
            &self.collection,
            &self.floorplan,
            &self.leaf,
            MinHashes,
            prefix,
        )?
        .with_max_message_len(max_message_len()))
    }
}

/// Salt length of the hiding configuration, in bytes.
pub const HIDING_SALT_LEN: usize = 32;

/// What a [`Blake3BasedTree`] with `SALT`-byte salts commits to: the cap and
/// the trapdoor.
pub type Blake3BasedOutput<const SALT: usize> =
    crate::CommitOutput<Vec<Digest28>, [u8; SALT], collection28::Layer>;

/// Why [`Blake3BasedTree::commit_blocks`] could not commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockCommitError {
    /// The block length is not a power of two that divides the message
    /// length, or the levels a block spans are not all binary.
    BlockLength,
    /// A block was dropped without being hashed.
    BlockNotHashed { block: usize },
    /// A block was given a number of symbols other than its length.
    SymbolCount { block: usize },
    /// A block was given a buffer that is not its length in whole rows.
    RowBytes { block: usize },
    /// The tree refused the message length, the salts or the layers.
    Tree(TreeError),
}

impl core::fmt::Display for BlockCommitError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::BlockLength => f.write_str(
                "the block length must be a power of two that divides the message length, and the tree \
                 must be binary over the levels one block spans",
            ),
            Self::BlockNotHashed { block } => {
                write!(f, "block {block} was not hashed: call `LeafBlock::hash` on every block")
            }
            Self::SymbolCount { block } => {
                write!(f, "block {block} was given a number of symbols other than `LeafBlock::len`")
            }
            Self::RowBytes { block } => write!(
                f,
                "block {block} was given a buffer that is not `RowBlock::len` rows of the tree's row length"
            ),
            Self::Tree(error) => write!(f, "the tree refused the commitment: {error:?}"),
        }
    }
}

impl core::error::Error for BlockCommitError {}

/// One block of consecutive leaves of a [`Blake3BasedTree::commit_blocks`]
/// run. It owns the places its digests go, so blocks can be hashed from
/// different threads, in any order.
#[repr(transparent)]
pub struct LeafBlock<'a, const SYMBOL: usize, const SALT: usize, const ENCODED: usize> {
    parts: BlockParts<'a, SALT>,
}

/// What a block writes with the leaf digests it is asked for: `leaves(key,
/// separator, salts, out)` fills `out` with the digests of this block's
/// leaves under the leaf layer's `key` and the `separator` of its first
/// leaf, and returns whether its input had the right shape.
///
/// Without `std` there is no lock in reach, so every block owns all of its
/// places from the start and the levels above the blocks are hashed after
/// `run` returns.
#[cfg(not(feature = "std"))]
struct BlockParts<'a, const SALT: usize> {
    index: usize,
    first: usize,
    /// The separator and key of the leaf layer, then of each level above it
    /// that a block spans.
    layers: &'a [(Separator<'static, SEPARATOR_LEN>, KeyedBlake3)],
    salts: &'a [[u8; SALT]],
    leaves: &'a mut [Digest28],
    /// This block's vertices of each spanned level, the lowest first.
    lower: &'a mut [&'a mut [Digest28]],
    state: &'a mut Result<(), BlockCommitError>,
    row_len: usize,
    wrong: fn(usize) -> BlockCommitError,
}

#[cfg(not(feature = "std"))]
impl<const SALT: usize> BlockParts<'_, SALT> {
    fn len(&self) -> usize {
        self.leaves.len()
    }

    fn row_len(&self) -> usize {
        self.row_len
    }

    fn range(&self) -> core::ops::Range<usize> {
        self.first..self.first + self.leaves.len()
    }

    /// Hash the block: its leaves, then every tree level inside it, and
    /// record the outcome.
    fn hash_with(
        &mut self,
        leaves: impl FnOnce(
            &KeyedBlake3,
            &Separator<'_, SEPARATOR_LEN>,
            &[[u8; SALT]],
            &mut [Digest28],
        ) -> bool,
    ) {
        let (separator, key) = &self.layers[0];
        if !leaves(
            key,
            &separator.starting_at(self.first),
            self.salts,
            self.leaves,
        ) {
            *self.state = Err((self.wrong)(self.index));
            return;
        }
        let node = Binary28 { serial: true };
        let mut below: &[Digest28] = self.leaves;
        for (t, (here, (separator, key))) in
            self.lower.iter_mut().zip(&self.layers[1..]).enumerate()
        {
            let first = self.first >> (t + 1);
            node.hash_vertices_into_keyed(key, &separator.starting_at(first), below, here);
            below = here;
        }
        *self.state = Ok(());
    }
}

/// A block of either committer: its position and the commit it belongs to.
///
/// With `std` the blocks are grouped, up to sixteen consecutive ones to a
/// group. A group's storage is split among its blocks when the first of
/// them is hashed, a block borrows its places from its group for as long as
/// it hashes, and the thread that hashes the last block of a group also
/// hashes the levels between the blocks' roots and the group's root. So
/// nothing is laid out per block before `run`, a block owns no memory, and
/// little is left to hash after `run`.
#[cfg(feature = "std")]
struct BlockParts<'a, const SALT: usize> {
    index: usize,
    shared: &'a BlockCommit<'a, SALT>,
}

/// The state of one `commit_blocks` run that its blocks share.
#[cfg(feature = "std")]
struct BlockCommit<'a, const SALT: usize> {
    /// The separator and key of the leaf layer, then of each level above it
    /// up to the groups' roots.
    layers: Vec<(Separator<'static, SEPARATOR_LEN>, KeyedBlake3)>,
    block_len: usize,
    /// Levels inside a block: `block_len = 2^spanned`.
    spanned: usize,
    /// Levels between a block's root and its group's root: a group has
    /// `2^climb` blocks.
    climb: usize,
    row_len: usize,
    groups: Vec<GroupCell<'a, SALT>>,
}

/// A group behind its lock, on cache lines of its own: neighbouring groups
/// are hashed on different threads at the same time, and every block takes
/// its group's lock twice.
#[cfg(feature = "std")]
#[repr(align(128))]
struct GroupCell<'a, const SALT: usize>(std::sync::Mutex<BlockGroup<'a, SALT>>);

/// One group of blocks: the places of its digests.
#[cfg(feature = "std")]
struct BlockGroup<'a, const SALT: usize> {
    salts: &'a [[u8; SALT]],
    /// `levels[t]`: this group's digests `t` levels above the leaves, from
    /// the leaf digests to the group's root. The levels below the blocks'
    /// roots are cut into `places` (and left empty here) when the first
    /// block borrows. One allocation holds the levels of every group.
    levels: &'a mut [&'a mut [Digest28]],
    /// `places[block * spanned + t]`: that block's digests `t` levels above
    /// the leaves, below its root. Empty while the block has them.
    places: Vec<&'a mut [Digest28]>,
    /// Bit `i`: block `i` of the group was hashed, or was given a wrong
    /// input.
    hashed: u32,
    failed: u32,
}

/// The most levels a block can span: its length is a power of two.
#[cfg(feature = "std")]
const MAX_SPANNED: usize = usize::BITS as usize;

#[cfg(feature = "std")]
impl<'a, const SALT: usize> BlockGroup<'a, SALT> {
    /// Move the places of block `slot` into `own` (one per level below the
    /// block's root, the leaf digests first) and return the block's salts.
    fn lend(
        &mut self,
        slot: usize,
        commit: &BlockCommit<'a, SALT>,
        own: &mut [&'a mut [Digest28]],
    ) -> &'a [[u8; SALT]] {
        let spanned = commit.spanned;
        if self.places.is_empty() && spanned > 0 {
            let mut places = Vec::with_capacity(spanned << commit.climb);
            for _ in 0..1usize << commit.climb {
                for (t, level) in self.levels[..spanned].iter_mut().enumerate() {
                    let cut = (commit.block_len >> t).min(level.len());
                    let (mine, rest) = core::mem::take(level).split_at_mut(cut);
                    places.push(mine);
                    *level = rest;
                }
            }
            self.places = places;
        }
        for (place, kept) in own.iter_mut().zip(&mut self.places[slot * spanned..]) {
            *place = core::mem::take(kept);
        }
        let first = (slot * commit.block_len).min(self.salts.len());
        let salts = &self.salts[first..];
        &salts[..commit.block_len.min(salts.len())]
    }

    /// Take the places of block `slot` back and record the block as hashed
    /// with this root, or as failed; once every block of the group is
    /// hashed, hash the group's levels above their roots.
    fn settle(
        &mut self,
        slot: usize,
        own: &mut [&'a mut [Digest28]],
        root: Option<Digest28>,
        group: usize,
        commit: &BlockCommit<'a, SALT>,
    ) {
        for (place, kept) in own
            .iter_mut()
            .zip(&mut self.places[slot * commit.spanned..])
        {
            *kept = core::mem::take(place);
        }
        let bit = 1u32 << slot;
        let Some(root) = root else {
            self.failed |= bit;
            self.hashed &= !bit;
            return;
        };
        self.levels[commit.spanned][slot] = root;
        self.hashed |= bit;
        self.failed &= !bit;
        if self.hashed.count_ones() != 1 << commit.climb {
            return;
        }
        let node = Binary28 { serial: true };
        for up in 1..=commit.climb {
            let level = commit.spanned + up;
            let (below, here) = self.levels.split_at_mut(level);
            let (separator, key) = &commit.layers[level];
            let first = (group << commit.climb) >> up;
            node.hash_vertices_into_keyed(
                key,
                &separator.starting_at(first),
                &*below[level - 1],
                &mut *here[0],
            );
        }
    }
}

#[cfg(feature = "std")]
fn locked<T>(mutex: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    // A panic in a block's hash leaves that block unhashed, which the commit
    // reports; the group's other state is still consistent.
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

#[cfg(feature = "std")]
impl<const SALT: usize> BlockParts<'_, SALT> {
    fn len(&self) -> usize {
        self.shared.block_len
    }

    fn row_len(&self) -> usize {
        self.shared.row_len
    }

    fn range(&self) -> core::ops::Range<usize> {
        let first = self.index * self.shared.block_len;
        first..first + self.shared.block_len
    }

    /// Hash the block: its leaves, then every tree level inside it, and
    /// hand its root to its group.
    fn hash_with(
        &mut self,
        leaves: impl FnOnce(
            &KeyedBlake3,
            &Separator<'_, SEPARATOR_LEN>,
            &[[u8; SALT]],
            &mut [Digest28],
        ) -> bool,
    ) {
        let commit = self.shared;
        let group = self.index >> commit.climb;
        let slot = self.index - (group << commit.climb);
        let cell = &commit.groups[group].0;
        // This block's places while it hashes: no allocation per block.
        let mut own: [&mut [Digest28]; MAX_SPANNED] = core::array::from_fn(|_| Default::default());
        let own = &mut own[..commit.spanned];
        let salts = locked(cell).lend(slot, commit, own);
        let first = self.index * commit.block_len;
        let (separator, key) = &commit.layers[0];
        let separator = separator.starting_at(first);
        let mut root = [[0u8; 28]];
        let hashed = match own.split_first_mut() {
            None => leaves(key, &separator, salts, &mut root),
            // Places of the wrong length: this block is being hashed twice
            // at once, which `&mut self` rules out.
            Some((digests, _)) if digests.len() != commit.block_len => false,
            Some((digests, lower)) => {
                leaves(key, &separator, salts, digests) && {
                    let node = Binary28 { serial: true };
                    let mut below: &[Digest28] = digests;
                    for (t, here) in lower.iter_mut().enumerate() {
                        let (separator, key) = &commit.layers[t + 1];
                        let first = first >> (t + 1);
                        node.hash_vertices_into_keyed(
                            key,
                            &separator.starting_at(first),
                            below,
                            here,
                        );
                        below = here;
                    }
                    let (separator, key) = &commit.layers[commit.spanned];
                    let first = first >> commit.spanned;
                    node.hash_vertices_into_keyed(
                        key,
                        &separator.starting_at(first),
                        below,
                        &mut root,
                    );
                    true
                }
            }
        };
        locked(cell).settle(slot, own, hashed.then_some(root[0]), group, commit);
    }
}

/// The position only: the layer keys are not printed.
impl<const SYMBOL: usize, const SALT: usize, const ENCODED: usize> core::fmt::Debug
    for LeafBlock<'_, SYMBOL, SALT, ENCODED>
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "LeafBlock {{ index: {}, range: {:?} }}",
            self.parts.index,
            self.range()
        )
    }
}

impl<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>
    LeafBlock<'_, SYMBOL, SALT, ENCODED>
{
    /// The position of this block: it holds leaves [`Self::range`].
    pub fn index(&self) -> usize {
        self.parts.index
    }

    /// The number of leaves in this block.
    pub fn len(&self) -> usize {
        self.parts.len()
    }

    /// Never: a block has at least one leaf.
    pub fn is_empty(&self) -> bool {
        self.parts.len() == 0
    }

    /// The indices of this block's leaves in the message.
    pub fn range(&self) -> core::ops::Range<usize> {
        self.parts.range()
    }

    /// Hash this block: its leaves from `symbols` (the symbols at
    /// [`Self::range`], with the salts given to `commit_blocks`), then every
    /// tree level inside the block while those digests are in cache. On the
    /// calling thread. A wrong number of symbols is reported by
    /// `commit_blocks`.
    pub fn hash(&mut self, symbols: &[[u8; SYMBOL]]) {
        self.parts.hash_with(|key, separator, salts, out| {
            if symbols.len() != out.len() {
                return false;
            }
            Blake3Leaf::<SYMBOL, SALT, 28, ENCODED> { serial: true }
                .hash_leaf_slots_into_keyed(key, separator, symbols, salts, out);
            true
        });
    }
}

/// A layer of `len` digests for the blocks to fill: one of the `spent`
/// layers when one has that length (its old digests are all overwritten),
/// otherwise new zeroed storage. With the `parallel` feature a long new layer
/// is zeroed on rayon's threads: under an allocator that hands back used
/// memory, zeroing tens of megabytes on the calling thread would hold up
/// every block.
fn digest_layer(spent: &mut Vec<Vec<Digest28>>, len: usize) -> Vec<Digest28> {
    if let Some(found) = spent.iter().position(|layer| layer.len() == len) {
        return spent.swap_remove(found);
    }
    #[cfg(feature = "parallel")]
    if len >= 1 << 14 {
        use rayon::prelude::*;
        return (0..len)
            .into_par_iter()
            .with_min_len(1 << 12)
            .map(|_| [0u8; 28])
            .collect();
    }
    vec![[0u8; 28]; len]
}

/// The body of the block committers: lay out the digest layers (reusing
/// `spent` ones of the right lengths), hand `run` one [`BlockParts`] per
/// block, then hash the levels above the blocks.
#[cfg(not(feature = "std"))]
#[allow(clippy::too_many_arguments)]
fn commit_in_blocks<'t, A, H, R, const SALT: usize>(
    tree: &Tree<'t, SEPARATOR_LEN, collection28::Collection, BasedLeafLayer<'t, A, H>, MinHashes>,
    message_len: usize,
    block_len: usize,
    salts: Vec<[u8; SALT]>,
    spent: Vec<collection28::Layer>,
    row_len: usize,
    wrong: fn(usize) -> BlockCommitError,
    run: impl FnOnce(Vec<BlockParts<'_, SALT>>) -> R,
) -> Result<(Blake3BasedOutput<SALT>, R), BlockCommitError>
where
    H: LeafLayerHasher<SEPARATOR_LEN, Salt = [u8; SALT]>,
{
    if salts.len() != message_len {
        return Err(BlockCommitError::Tree(TreeError::LengthMismatch));
    }
    if !tree.is_valid_placement(message_len) {
        return Err(BlockCommitError::Tree(TreeError::InvalidPlacement));
    }
    let depth = tree.depth();
    let spanned = block_len.trailing_zeros() as usize;
    if !block_len.is_power_of_two()
        || !message_len.is_multiple_of(block_len)
        || spanned > depth
        || (0..spanned).any(|t| tree.arity(depth - 1 - t) != 2)
    {
        return Err(BlockCommitError::BlockLength);
    }
    let layers: Vec<_> = (0..=spanned)
        .map(|t| {
            let separator = tree.level_separator(message_len, depth - t);
            let key = layer_key(&separator);
            (separator, key)
        })
        .collect();
    let count = message_len / block_len;
    let mut spent: Vec<Vec<Digest28>> = spent.into_iter().map(Into::into).collect();
    let mut leaves = digest_layer(&mut spent, message_len);
    let mut lower: Vec<Vec<Digest28>> = (1..=spanned)
        .map(|t| digest_layer(&mut spent, message_len >> t))
        .collect();
    drop(spent);
    let mut states = vec![Ok(()); count];
    for (block, state) in states.iter_mut().enumerate() {
        *state = Err(BlockCommitError::BlockNotHashed { block });
    }
    let returned = {
        let mut pieces: Vec<_> = lower
            .iter_mut()
            .enumerate()
            .map(|(t, level)| level.chunks_mut(block_len >> (t + 1)))
            .collect();
        // Every block's part of every spanned level, block by block, in one
        // allocation: a vector per block would cost a heap round trip each.
        // Filled level by level, which is a plain strided loop.
        let mut parts: Vec<&mut [Digest28]> = Vec::new();
        parts.resize_with(count * spanned, Default::default);
        for (t, level) in pieces.iter_mut().enumerate() {
            for (place, piece) in parts[t..].iter_mut().step_by(spanned).zip(level) {
                *place = piece;
            }
        }
        let mut parts = parts.chunks_mut(spanned.max(1));
        let blocks = leaves
            .chunks_mut(block_len)
            .zip(salts.chunks(block_len))
            .zip(states.iter_mut())
            .enumerate()
            .map(|(index, ((leaves, salts), state))| BlockParts {
                index,
                first: index * block_len,
                layers: &layers,
                salts,
                leaves,
                lower: parts.next().unwrap_or_default(),
                state,
                row_len,
                wrong,
            })
            .collect();
        run(blocks)
    };
    if let Some(error) = states.into_iter().find_map(Result::err) {
        return Err(error);
    }
    let lower = lower.into_iter().map(Into::into).collect();
    tree.commit_leaf_digests_above(leaves.into(), lower, salts)
        .map(|committed| (committed, returned))
        .map_err(BlockCommitError::Tree)
}

/// The body of the block committers: lay out the digest layers (reusing
/// `spent` ones of the right lengths), hand `run` its blocks, then hash the
/// levels above the groups of blocks.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn commit_in_blocks<'t, A, H, R, const SALT: usize>(
    tree: &Tree<'t, SEPARATOR_LEN, collection28::Collection, BasedLeafLayer<'t, A, H>, MinHashes>,
    message_len: usize,
    block_len: usize,
    salts: Vec<[u8; SALT]>,
    spent: Vec<collection28::Layer>,
    row_len: usize,
    wrong: fn(usize) -> BlockCommitError,
    run: impl FnOnce(Vec<BlockParts<'_, SALT>>) -> R,
) -> Result<(Blake3BasedOutput<SALT>, R), BlockCommitError>
where
    H: LeafLayerHasher<SEPARATOR_LEN, Salt = [u8; SALT]>,
{
    if salts.len() != message_len {
        return Err(BlockCommitError::Tree(TreeError::LengthMismatch));
    }
    let Some(carries) = tree.placement_for(message_len) else {
        return Err(BlockCommitError::Tree(TreeError::InvalidPlacement));
    };
    let depth = tree.depth();
    let spanned = block_len.trailing_zeros() as usize;
    if !block_len.is_power_of_two()
        || !message_len.is_multiple_of(block_len)
        || spanned > depth
        || (0..spanned).any(|t| tree.arity(depth - 1 - t) != 2)
    {
        return Err(BlockCommitError::BlockLength);
    }
    let count = message_len / block_len;
    // Group the blocks while the level above is binary, carries nothing and
    // gives whole groups: up to four levels, sixteen blocks to a group.
    let mut climb = 0;
    while climb < 4
        && count > 0
        && spanned + climb < depth
        && (count >> climb).is_multiple_of(2)
        && tree.arity(depth - 1 - (spanned + climb)) == 2
        && !carries[depth - 1 - (spanned + climb)]
    {
        climb += 1;
    }
    let top = spanned + climb;
    let layers: Vec<_> = (0..=top)
        .map(|t| {
            let separator = tree.level_separator(message_len, depth - t);
            let key = layer_key(&separator);
            (separator, key)
        })
        .collect();
    let mut spent: Vec<Vec<Digest28>> = spent.into_iter().map(Into::into).collect();
    let mut leaves = digest_layer(&mut spent, message_len);
    let mut lower: Vec<Vec<Digest28>> = (1..=top)
        .map(|t| digest_layer(&mut spent, message_len >> t))
        .collect();
    drop(spent);
    let group_len = block_len << climb;
    let (returned, failure) = {
        let mut pieces: Vec<_> = core::iter::once(&mut leaves)
            .chain(lower.iter_mut())
            .enumerate()
            .map(|(t, level)| level.chunks_mut(group_len >> t))
            .collect();
        // Every group's part of every level up to the groups' roots, group
        // by group, in one allocation.
        let mut levels: Vec<&mut [Digest28]> = Vec::with_capacity((count >> climb) * (top + 1));
        for _ in 0..count >> climb {
            levels.extend(pieces.iter_mut().filter_map(Iterator::next));
        }
        let groups = salts
            .chunks(group_len)
            .zip(levels.chunks_mut(top + 1))
            .map(|(salts, levels)| {
                GroupCell(std::sync::Mutex::new(BlockGroup {
                    salts,
                    levels,
                    places: Vec::new(),
                    hashed: 0,
                    failed: 0,
                }))
            })
            .collect();
        let shared = BlockCommit {
            layers,
            block_len,
            spanned,
            climb,
            row_len,
            groups,
        };
        let blocks = (0..count)
            .map(|index| BlockParts {
                index,
                shared: &shared,
            })
            .collect();
        let returned = run(blocks);
        // The first block that was not hashed, or was hashed from a wrong
        // input.
        let failure = shared.groups.iter().enumerate().find_map(|(group, cell)| {
            let cell = locked(&cell.0);
            let slot = (!cell.hashed).trailing_zeros();
            (slot < 1 << climb).then(|| {
                let block = (group << climb) + slot as usize;
                if cell.failed >> slot & 1 == 1 {
                    wrong(block)
                } else {
                    BlockCommitError::BlockNotHashed { block }
                }
            })
        });
        (returned, failure)
    };
    if let Some(error) = failure {
        return Err(error);
    }
    let lower = lower.into_iter().map(Into::into).collect();
    tree.commit_leaf_digests_above(leaves.into(), lower, salts)
        .map(|committed| (committed, returned))
        .map_err(BlockCommitError::Tree)
}

impl<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>
    Blake3BasedTree<'_, Blake3Leaf<SYMBOL, SALT, 28, ENCODED>, SYMBOL>
{
    /// Commit to a message that is produced block by block, hashing each
    /// block's leaves and the tree levels inside it as soon as its symbols
    /// exist, while they are in cache. The message is never held whole by
    /// the library and nothing is copied.
    ///
    /// `run` receives the blocks, `message_len / block_len` of them in
    /// order, and must call [`LeafBlock::hash`] on each, from any threads:
    ///
    /// ```
    /// # use ark_mc::hashers::blake3_byte_layout::{Blake3BasedConfig, Blake3Leaf};
    /// let leaf = Blake3Leaf::<64, 16, 28, 128>::default();
    /// let config = Blake3BasedConfig::arity2(&[1; 32], &[2; 32], 10, 1, leaf);
    /// let tree = config.tree().unwrap();
    /// let salts = vec![[7u8; 16]; 1024];
    /// let (committed, ()) = tree
    ///     .commit_blocks(1024, 256, salts, |blocks| {
    ///         for mut block in blocks {
    ///             // Compute this block's rows here; they are hashed at once.
    ///             let rows: Vec<[u8; 64]> = block.range().map(|i| [i as u8; 64]).collect();
    ///             block.hash(&rows);
    ///         }
    ///     })
    ///     .unwrap();
    /// assert_eq!(committed.commitment.len(), 1);
    /// ```
    ///
    /// The output is that of `commit_based` on the whole message with the
    /// same salts, so it opens and verifies as usual. `block_len` is a power
    /// of two that divides `message_len`; a block of a few thousand leaves
    /// (its digests fit the L2 cache) is a good choice. The value `run`
    /// returns is passed through.
    pub fn commit_blocks<R>(
        &self,
        message_len: usize,
        block_len: usize,
        salts: Vec<[u8; SALT]>,
        run: impl FnOnce(Vec<LeafBlock<'_, SYMBOL, SALT, ENCODED>>) -> R,
    ) -> Result<(Blake3BasedOutput<SALT>, R), BlockCommitError> {
        self.commit_blocks_reusing(message_len, block_len, salts, Vec::new(), run)
    }

    /// [`Self::commit_blocks`] that takes its digest storage from `spent`,
    /// the layers of a commitment that is no longer needed
    /// (`output.trapdoor.layers`), instead of allocating and zeroing it. A
    /// prover that commits to messages of one length again and again saves
    /// the zeroing, which is tens of megabytes for a million leaves.
    ///
    /// Only the lengths of the spent layers matter: a layer is reused where
    /// one of that length is needed, and the rest are dropped. Every reused
    /// digest is overwritten, and the commit fails unless every block was
    /// hashed, so the output is exactly that of `commit_blocks`.
    pub fn commit_blocks_reusing<R>(
        &self,
        message_len: usize,
        block_len: usize,
        salts: Vec<[u8; SALT]>,
        spent: Vec<collection28::Layer>,
        run: impl FnOnce(Vec<LeafBlock<'_, SYMBOL, SALT, ENCODED>>) -> R,
    ) -> Result<(Blake3BasedOutput<SALT>, R), BlockCommitError> {
        commit_in_blocks(
            self,
            message_len,
            block_len,
            salts,
            spent,
            0,
            |block| BlockCommitError::SymbolCount { block },
            |blocks| {
                run(blocks
                    .into_iter()
                    .map(|parts| LeafBlock { parts })
                    .collect())
            },
        )
    }
}

/// Rows of one length laid end to end: what [`RowSlices`] hands
/// [`Blake3RowLeaf`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowBytes {
    /// Every row, in order; empty unless `uniform`.
    bytes: Vec<u8>,
    row_len: usize,
    rows: usize,
    /// Whether every row had `row_len` bytes.
    uniform: bool,
}

impl RowBytes {
    /// The number of rows.
    pub fn len(&self) -> usize {
        self.rows
    }

    /// Whether there are no rows.
    pub fn is_empty(&self) -> bool {
        self.rows == 0
    }
}

/// The leaf adapter of a tree whose row length is chosen at run time: each
/// symbol is one row, held as any `R` that derefs to its bytes (`&[u8]`,
/// `Vec<u8>`, `Box<[u8]>`). A row of another length than the configured one
/// makes `commit_based` fail with `TreeError::LeafInput` and `verify_based`
/// return `false`.
#[derive(Clone, Copy, Debug)]
pub struct RowSlices<R> {
    row_len: usize,
    // Covariant in `R`: a tree made for `&'static [u8]` rows takes rows
    // borrowed for any shorter time.
    rows: core::marker::PhantomData<R>,
}

impl<R> RowSlices<R> {
    /// Rows of `row_len` bytes.
    pub const fn new(row_len: usize) -> Self {
        Self {
            row_len,
            rows: core::marker::PhantomData,
        }
    }
}

impl<R: AsRef<[u8]>> crate::LayerAdapter for RowSlices<R> {
    type Input = [R];
    type Output = RowBytes;

    fn adapt_layer(&self, input: &[R]) -> RowBytes {
        let uniform = input.iter().all(|row| row.as_ref().len() == self.row_len);
        let mut bytes = Vec::new();
        if uniform {
            bytes.reserve_exact(input.len() * self.row_len);
            for row in input {
                bytes.extend_from_slice(row.as_ref());
            }
        }
        RowBytes {
            bytes,
            row_len: self.row_len,
            rows: input.len(),
            uniform,
        }
    }
}

/// [`Blake3Leaf`] for a row length chosen at run time: leaves of `row_len`
/// bytes with `SALT`-byte salts and `D`-byte digests. Its digests are those
/// of `Blake3Leaf<row_len, SALT, D, _>` under the same separator, so the two
/// trees commit to the same cap and accept each other's openings.
#[derive(Clone, Copy, Debug)]
pub struct Blake3RowLeaf<const SALT: usize, const D: usize> {
    row_len: usize,
    /// Hash whole layers on the calling thread even with the `parallel` feature.
    pub serial: bool,
}

impl<const SALT: usize, const D: usize> Blake3RowLeaf<SALT, D> {
    /// Leaves over rows of `row_len` bytes. A leaf is one BLAKE3 chunk:
    /// `row_len` is at least 1 and `row_len + SALT + 8` at most 1024.
    pub fn new(row_len: usize) -> Result<Self, RowShapeError> {
        if row_len == 0 || row_len.saturating_add(SALT) > 1024 - TAG {
            return Err(RowShapeError::RowLength {
                row_len,
                salt_len: SALT,
            });
        }
        Ok(Self {
            row_len,
            serial: false,
        })
    }

    /// The row length, in bytes.
    pub fn row_len(&self) -> usize {
        self.row_len
    }

    /// The leaves of `rows` (`row_len` bytes each, end to end), one per salt.
    fn leaves(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        rows: &[u8],
        salts: &[[u8; SALT]],
        parallel: bool,
    ) -> Result<Vec<[u8; D]>, RowShapeError> {
        let mut out = vec![[0u8; D]; salts.len()];
        row_leaves::<D, D>(
            &layer_key(separator),
            separator,
            rows,
            self.row_len,
            salts.as_flattened(),
            SALT,
            &mut out,
            parallel,
        )?;
        Ok(out)
    }
}

impl<const SALT: usize, const D: usize> LeafLayerHasher<SEPARATOR_LEN> for Blake3RowLeaf<SALT, D> {
    type InputLayer = RowBytes;
    type OutputLayer = Vec<[u8; D]>;
    type Salt = [u8; SALT];

    fn max_message_len(&self) -> usize {
        max_message_len()
    }

    /// Whether every row has this hasher's row length.
    fn accepts(&self, input: &RowBytes) -> bool {
        input.uniform && input.row_len == self.row_len
    }

    /// One digest per row. No digests (which a tree refuses) for rows this
    /// hasher does not accept, or if the rows and salts differ in number.
    fn hash_layer(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        input: &RowBytes,
        salts: &[[u8; SALT]],
    ) -> Vec<[u8; D]> {
        if !self.accepts(input) || input.rows != salts.len() {
            return Vec::new();
        }
        self.leaves(separator, &input.bytes, salts, !self.serial)
            .unwrap_or_default()
    }
}

/// Based, for a row length chosen at run time: a uniform keyed-BLAKE3 tree
/// of 28-byte digests over rows of `row_len` bytes, each hashed with a
/// `SALT`-byte salt (`SALT = 0`: unsalted). The run-time counterpart of
/// [`Blake3BasedConfig`] with a [`Blake3Leaf`]: same commitment, trapdoor
/// and openings for the same rows and salts.
///
/// `R` is how a row is held when it is passed as one symbol, to
/// `commit_based`, `open_based` and in an [`Opening`](crate::Opening):
/// `&[u8]` borrows it, `Vec<u8>` owns it. Rows that lie end to end in one
/// buffer are committed without being copied by `commit_rows` and
/// `commit_blocks`.
///
/// ```
/// # use ark_mc::hashers::blake3_byte_layout::{Blake3RowsConfig, Digest28};
/// let row_len = 320; // not known when this is compiled
/// let rows: Vec<u8> = (0..8 * row_len).map(|i| i as u8).collect();
/// let config = Blake3RowsConfig::<&[u8], 16>::arity2(&[1; 32], &[2; 32], 3, 1, row_len).unwrap();
/// let tree = config.tree().unwrap();
/// let committed = tree.commit_rows(&rows, vec![[7u8; 16]; 8]).unwrap();
///
/// let positions = [2, 5];
/// let opened: Vec<&[u8]> = positions.iter().map(|&i| &rows[i * row_len..][..row_len]).collect();
/// let opening = tree.open_based(&opened, &committed.trapdoor, &positions).unwrap();
/// assert!(tree.verify_based(&committed.commitment, 8, &positions, &opening));
/// ```
#[derive(Clone, Debug)]
pub struct Blake3RowsConfig<R, const SALT: usize> {
    collection: collection28::Collection,
    floorplan: Floorplan<collection28::AdapterKey, collection28::HasherKey>,
    leaf: Blake3RowLeaf<SALT, 28>,
    adapter: RowSlices<R>,
    protocol_id: [u8; 32],
    session_id: [u8; 32],
    cap_width: usize,
}

/// The tree a [`Blake3RowsConfig`] configures.
pub type Blake3RowsTree<'a, R, const SALT: usize> = Tree<
    'a,
    SEPARATOR_LEN,
    collection28::Collection,
    BasedLeafLayer<'a, RowSlices<R>, Blake3RowLeaf<SALT, 28>>,
    MinHashes,
>;

impl<R: AsRef<[u8]>, const SALT: usize> Blake3RowsConfig<R, SALT> {
    /// `depth` levels of the given arity above the leaf layer, under a cap of
    /// at most `cap_width` digests: up to `cap_width * arity^depth` rows of
    /// `row_len` bytes. `serial` keeps every hash on the calling thread.
    /// Fails if a row and its salt do not fit one BLAKE3 chunk
    /// (`row_len + SALT + 8` at most 1024, `row_len` at least 1).
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
        row_len: usize,
        serial: bool,
    ) -> Result<Self, RowShapeError> {
        let mut leaf = Blake3RowLeaf::new(row_len)?;
        leaf.serial = serial;
        let hasher = hasher_key(arity);
        Ok(Self {
            collection: collection28::Collection::new(
                Blake3Node { serial },
                Blake3Node { serial },
                Blake3Node { serial },
            ),
            floorplan: Floorplan::new(vec![(collection28::AdapterKey::Identity, hasher); depth]),
            leaf,
            adapter: RowSlices::new(row_len),
            protocol_id: *protocol_id,
            session_id: *session_id,
            cap_width,
        })
    }

    /// Preset: keyed BLAKE3 at every level, arity 2. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
        row_len: usize,
    ) -> Result<Self, RowShapeError> {
        Self::new(
            protocol_id,
            session_id,
            Arity::Two,
            depth,
            cap_width,
            row_len,
            false,
        )
    }

    /// Preset: keyed BLAKE3 at every level, arity 8. Fewest hashes to commit.
    pub fn arity8(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
        row_len: usize,
    ) -> Result<Self, RowShapeError> {
        Self::new(
            protocol_id,
            session_id,
            Arity::Eight,
            depth,
            cap_width,
            row_len,
            false,
        )
    }

    /// The row length, in bytes.
    pub fn row_len(&self) -> usize {
        self.leaf.row_len
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Blake3RowsTree<'_, R, SALT>, TreeError> {
        let prefix = Separator::prefix(&self.protocol_id, &self.session_id)
            .ok_or(TreeError::SeparatorLength)?;
        Ok(Tree::based(
            &self.adapter,
            self.cap_width,
            &self.collection,
            &self.floorplan,
            &self.leaf,
            MinHashes,
            prefix,
        )?
        .with_max_message_len(max_message_len()))
    }
}

/// One block of consecutive rows of a [`Blake3RowsTree::commit_blocks`] run:
/// [`LeafBlock`] for a row length chosen at run time.
#[repr(transparent)]
pub struct RowBlock<'a, const SALT: usize> {
    parts: BlockParts<'a, SALT>,
}

/// The position only: the layer keys are not printed.
impl<const SALT: usize> core::fmt::Debug for RowBlock<'_, SALT> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "RowBlock {{ index: {}, range: {:?} }}",
            self.parts.index,
            self.range()
        )
    }
}

impl<const SALT: usize> RowBlock<'_, SALT> {
    /// The position of this block: it holds rows [`Self::range`].
    pub fn index(&self) -> usize {
        self.parts.index
    }

    /// The number of rows in this block.
    pub fn len(&self) -> usize {
        self.parts.len()
    }

    /// Never: a block has at least one row.
    pub fn is_empty(&self) -> bool {
        self.parts.len() == 0
    }

    /// The indices of this block's rows in the message.
    pub fn range(&self) -> core::ops::Range<usize> {
        self.parts.range()
    }

    /// Hash this block: its leaves from `rows` (the rows at [`Self::range`]
    /// end to end, with the salts given to `commit_blocks`), then every tree
    /// level inside the block while those digests are in cache. On the
    /// calling thread. A buffer of another length than [`Self::len`] rows is
    /// reported by `commit_blocks`.
    pub fn hash(&mut self, rows: &[u8]) {
        let row_len = self.parts.row_len();
        // The tree's row length fits a chunk: only the buffer can be wrong.
        self.parts.hash_with(|key, separator, salts, out| {
            row_leaves::<28, 28>(
                key,
                separator,
                rows,
                row_len,
                salts.as_flattened(),
                SALT,
                out,
                false,
            )
            .is_ok()
        });
    }
}

impl<R: AsRef<[u8]>, const SALT: usize> Blake3RowsTree<'_, R, SALT> {
    /// The row length, in bytes.
    pub fn row_len(&self) -> usize {
        self.leaf_layer.hasher().row_len
    }

    /// As `commit_based`, for rows that lie end to end in `rows`
    /// (`salts.len()` of them): they are hashed where they are, and the
    /// salts are moved into the trapdoor.
    pub fn commit_rows(
        &self,
        rows: &[u8],
        salts: Vec<[u8; SALT]>,
    ) -> Result<Blake3BasedOutput<SALT>, TreeError> {
        let message_len = salts.len();
        if message_len.checked_mul(self.row_len()) != Some(rows.len()) {
            return Err(TreeError::LengthMismatch);
        }
        if !self.is_valid_placement(message_len) {
            return Err(TreeError::InvalidPlacement);
        }
        let leaf = self.leaf_layer.hasher();
        let leaves = leaf
            .leaves(
                &self.leaf_separator(message_len),
                rows,
                &salts,
                !leaf.serial,
            )
            .map_err(|_| TreeError::LengthMismatch)?;
        self.commit_leaf_digests(leaves.into(), salts)
    }

    /// [`Blake3BasedTree::commit_blocks`] for this tree: commit to rows that
    /// are produced block by block, hashing each block's leaves and the tree
    /// levels inside it as soon as its rows exist, on the caller's threads.
    ///
    /// `run` receives `message_len / block_len` blocks in order and must
    /// call [`RowBlock::hash`] on each with that block's rows end to end:
    ///
    /// ```
    /// # use ark_mc::hashers::blake3_byte_layout::Blake3RowsConfig;
    /// let row_len = 64;
    /// let config = Blake3RowsConfig::<&[u8], 16>::arity2(&[1; 32], &[2; 32], 10, 1, row_len).unwrap();
    /// let tree = config.tree().unwrap();
    /// let salts = vec![[7u8; 16]; 1024];
    /// let (committed, ()) = tree
    ///     .commit_blocks(1024, 256, salts, |blocks| {
    ///         for mut block in blocks {
    ///             // Compute this block's rows here; they are hashed at once.
    ///             let rows: Vec<u8> = block.range().flat_map(|i| vec![i as u8; row_len]).collect();
    ///             block.hash(&rows);
    ///         }
    ///     })
    ///     .unwrap();
    /// assert_eq!(committed.commitment.len(), 1);
    /// ```
    ///
    /// The output is that of `commit_rows` on the whole buffer with the same
    /// salts. `block_len` is a power of two that divides `message_len`.
    pub fn commit_blocks<T>(
        &self,
        message_len: usize,
        block_len: usize,
        salts: Vec<[u8; SALT]>,
        run: impl FnOnce(Vec<RowBlock<'_, SALT>>) -> T,
    ) -> Result<(Blake3BasedOutput<SALT>, T), BlockCommitError> {
        self.commit_blocks_reusing(message_len, block_len, salts, Vec::new(), run)
    }

    /// [`Self::commit_blocks`] that takes its digest storage from `spent`,
    /// the layers of a commitment that is no longer needed
    /// (`output.trapdoor.layers`), instead of allocating and zeroing it; see
    /// [`Blake3BasedTree::commit_blocks_reusing`]. The output is exactly
    /// that of `commit_blocks`.
    pub fn commit_blocks_reusing<T>(
        &self,
        message_len: usize,
        block_len: usize,
        salts: Vec<[u8; SALT]>,
        spent: Vec<collection28::Layer>,
        run: impl FnOnce(Vec<RowBlock<'_, SALT>>) -> T,
    ) -> Result<(Blake3BasedOutput<SALT>, T), BlockCommitError> {
        let row_len = self.row_len();
        commit_in_blocks(
            self,
            message_len,
            block_len,
            salts,
            spent,
            row_len,
            |block| BlockCommitError::RowBytes { block },
            |blocks| run(blocks.into_iter().map(|parts| RowBlock { parts }).collect()),
        )
    }
}

/// The leaf hasher of [`Blake3HidingConfig`]:
/// `ENCODED = encoded_len(SYMBOL + 32)`.
pub type Blake3HidingLeaf<const SYMBOL: usize, const ENCODED: usize> =
    Blake3Leaf<SYMBOL, HIDING_SALT_LEN, 28, ENCODED>;

/// The tree a [`Blake3HidingConfig`] configures.
pub type Blake3HidingTree<'a, const SYMBOL: usize, const ENCODED: usize> =
    Blake3BasedTree<'a, Blake3HidingLeaf<SYMBOL, ENCODED>, SYMBOL>;

/// Hiding: a uniform keyed-BLAKE3 tree of 28-byte digests over `SYMBOL`-byte
/// symbols, each hashed with its own 32-byte salt by [`Blake3Leaf`];
/// `ENCODED` must equal `encoded_len(SYMBOL + 32)`. Commit with
/// `commit_hiding` (feature `rand`), which samples the salts.
///
/// - The salts must be uniform and independent, one per symbol, and secret
///   until opened: hiding rests on them alone. `commit_hiding` draws them
///   from a cryptographic RNG; a caller that passes its own salts to
///   `commit_based` must sample them the same way.
/// - The protocol id must fix the symbol width and the salt width. The
///   separator binds the ids, the message length and positions, not the
///   configuration, so two configurations under one protocol id are not
///   separated.
/// - Unsalted trees, and trees whose salts the caller supplies, use
///   [`Blake3BasedConfig`].
///
/// The leaf hasher is fixed; a leaf with another salt width does not fit:
///
/// ```compile_fail
/// use ark_mc::hashers::blake3_byte_layout::{Blake3HidingConfig, Blake3Leaf};
/// let _ = Blake3HidingConfig::<Blake3Leaf<32, 8, 28, 64>, 32>::arity2(&[1; 32], &[2; 32], 3, 1);
/// ```
#[derive(Clone, Debug)]
pub struct Blake3HidingConfig<const SYMBOL: usize, const ENCODED: usize> {
    based: Blake3BasedConfig<Blake3HidingLeaf<SYMBOL, ENCODED>, SYMBOL>,
}

impl<const SYMBOL: usize, const ENCODED: usize> Blake3HidingConfig<SYMBOL, ENCODED> {
    /// `depth` levels of the given arity above the leaf layer, under a cap of
    /// at most `cap_width` digests: up to `cap_width * arity^depth` symbols.
    /// `serial` keeps every hash on the calling thread.
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
        serial: bool,
    ) -> Self {
        Self {
            based: Blake3BasedConfig::new(
                protocol_id,
                session_id,
                arity,
                depth,
                cap_width,
                Blake3Leaf { serial },
                serial,
            ),
        }
    }

    /// Preset: keyed BLAKE3 at every level, arity 2, hiding. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Two, depth, cap_width, false)
    }

    /// Preset: keyed BLAKE3 at every level, arity 8, hiding. Fewest hashes to commit.
    pub fn arity8(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(
            protocol_id,
            session_id,
            Arity::Eight,
            depth,
            cap_width,
            false,
        )
    }

    /// The internal hasher of binary levels, for callers that hash bottom
    /// levels themselves before [`Tree::commit_leaf_digests_above`].
    pub fn binary(&self) -> &Binary28 {
        self.based.binary()
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Blake3HidingTree<'_, SYMBOL, ENCODED>, TreeError> {
        self.based.tree()
    }
}

#[cfg(feature = "rand")]
impl<const SYMBOL: usize, const ENCODED: usize> Blake3HidingTree<'_, SYMBOL, ENCODED> {
    /// Commit to `message` with one fresh 32-byte salt per symbol drawn from
    /// `rng`: the output `commit_based` gives under those salts, which the
    /// trapdoor holds. The length and placement are checked before anything
    /// is sampled; a failure of `rng` returns [`TreeError::Randomness`].
    pub fn commit_hiding<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[[u8; SYMBOL]],
        rng: &mut R,
    ) -> Result<
        crate::CommitOutput<Vec<Digest28>, [u8; HIDING_SALT_LEN], collection28::Layer>,
        TreeError,
    > {
        self.commit_with_fresh_salts(message, rng)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn separator(message_len: usize, level: u16) -> Separator<'static, SEPARATOR_LEN> {
        Separator::for_layer(
            &Separator::prefix(&[0xa0; 32], &[0xb0; 32]).unwrap(),
            message_len,
            level,
        )
    }

    fn reference(separator: &Separator<'_, SEPARATOR_LEN>, encoding: &[u8]) -> [u8; 32] {
        // `ark-hashers` tests this against the official `blake3` crate.
        ark_hashers::KeyedBlake3::derive(CONTEXT, separator.layer_bytes()).hash(encoding)
    }

    #[test]
    fn presets_match_general_constructor() {
        let leaf = Blake3Leaf::<64, 8, 28, 128>::default();
        let symbols: Vec<[u8; 64]> = (0..100usize).map(|i| [i as u8; 64]).collect();
        let salts: Vec<[u8; 8]> = (0..100usize).map(|i| [i as u8; 8]).collect();
        for (arity, depth, preset) in [
            (
                Arity::Two,
                7,
                Blake3BasedConfig::arity2(&[1; 32], &[2; 32], 7, 1, leaf),
            ),
            (
                Arity::Eight,
                3,
                Blake3BasedConfig::arity8(&[1; 32], &[2; 32], 3, 1, leaf),
            ),
        ] {
            let general = Blake3BasedConfig::new(&[1; 32], &[2; 32], arity, depth, 1, leaf, false);
            let a = preset
                .tree()
                .unwrap()
                .commit_based::<_, Vec<Digest28>>(&symbols, &salts);
            let b = general
                .tree()
                .unwrap()
                .commit_based::<_, Vec<Digest28>>(&symbols, &salts);
            assert_eq!(a.unwrap().commitment, b.unwrap().commitment);
        }
    }

    /// Every vertex is the standard keyed BLAKE3 hash of its documented encoding.
    #[test]
    fn vertex_layout() {
        let separator = separator(77, 3);
        let children: Vec<[u8; 28]> = (0..39u8).map(|i| [i; 28]).collect();

        let digests = Binary28::default().hash_layer(&separator, &children);
        assert_eq!(digests.len(), 20);
        for (vertex, digest) in digests.iter().enumerate() {
            let own = &children[2 * vertex..children.len().min(2 * vertex + 2)];
            let mut enc = [0u8; 64];
            enc[..28 * own.len()].copy_from_slice(own.as_flattened());
            enc[56..63].copy_from_slice(&(vertex as u64).to_le_bytes()[..7]);
            enc[63] = own.len() as u8;
            assert_eq!(digest[..], reference(&separator, &enc)[..28]);
        }

        let digests = Octal28::default().hash_layer(&separator, &children);
        assert_eq!(digests.len(), 5);
        let mut enc = [0u8; 256];
        enc[..28 * 7].copy_from_slice(children[32..].as_flattened());
        enc[248..255].copy_from_slice(&4u64.to_le_bytes()[..7]);
        enc[255] = 7;
        assert_eq!(digests[4][..], reference(&separator, &enc)[..28]);
    }

    #[test]
    fn leaf_layout_and_ranges() {
        let separator = separator(40, 9);
        let symbols: Vec<[u8; 100]> = (0..40u8).map(|i| [i; 100]).collect();
        let salts: Vec<[u8; 16]> = (0..40u8).map(|i| [!i; 16]).collect();
        let leaf = Blake3Leaf::<100, 16, 28, 128>::default();
        let all = leaf.hash_layer(&separator, &symbols, &salts);
        let mut enc = [0u8; 128];
        enc[..100].copy_from_slice(&symbols[37]);
        enc[100..116].copy_from_slice(&salts[37]);
        enc[120..127].copy_from_slice(&37u64.to_le_bytes()[..7]);
        enc[127] = 1;
        assert_eq!(all[37][..], reference(&separator, &enc)[..28]);

        // Hashing in blocks at their offsets gives the same digests.
        let mut streamed = vec![[0u8; 28]; 40];
        for (block, out) in streamed.chunks_mut(7).enumerate() {
            let first = 7 * block;
            leaf.hash_leaves_into(
                &separator.starting_at(first),
                &symbols[first..first + out.len()],
                &salts[first..first + out.len()],
                out,
            );
        }
        assert_eq!(streamed, all);
    }

    /// The keyed leaf entry, in runs at their offsets, gives the digests of
    /// `hash_layer`.
    #[test]
    fn keyed_leaves_match() {
        let separator = separator(64, 6);
        let (symbols, salts) = data(37);
        let leaf = Blake3Leaf::<48, 8, 28, 64>::default();
        let all = leaf.hash_layer(&separator, &symbols, &salts);
        let key = layer_key(&separator);
        let mut streamed = vec![[0u8; 28]; 37];
        for (block, out) in streamed.chunks_mut(5).enumerate() {
            let first = 5 * block;
            leaf.hash_leaves_into_keyed(
                &key,
                &separator.starting_at(first),
                &symbols[first..first + out.len()],
                &salts[first..first + out.len()],
                out,
            );
        }
        assert_eq!(streamed, all);
    }

    /// The slot entries give the digests of the plain ones, in the first
    /// `D` bytes of each slot, and clear the rest.
    #[test]
    fn slot_entries_match() {
        fn leaves<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>() {
            let separator = separator(64, 6);
            let symbols: Vec<[u8; SYMBOL]> = (0..37usize)
                .map(|i| core::array::from_fn(|b| (i * 31 + b * 7) as u8))
                .collect();
            let salts: Vec<[u8; SALT]> = (0..37usize).map(|i| [!(i as u8); SALT]).collect();
            let leaf = Blake3Leaf::<SYMBOL, SALT, 28, ENCODED>::default();
            let all = leaf.hash_layer(&separator, &symbols, &salts);
            let key = layer_key(&separator);
            // Runs of 21 (a full SIMD batch and a rest) and of 3.
            for run in [21, 3] {
                let (mut wide, mut exact) = (vec![[0xffu8; 32]; 37], vec![[0xffu8; 28]; 37]);
                for first in (0..37).step_by(run) {
                    let end = 37.min(first + run);
                    let separator = separator.starting_at(first);
                    let (symbols, salts) = (&symbols[first..end], &salts[first..end]);
                    leaf.hash_leaf_slots_into_keyed(
                        &key,
                        &separator,
                        symbols,
                        salts,
                        &mut wide[first..end],
                    );
                    leaf.hash_leaf_slots_into_keyed(
                        &key,
                        &separator,
                        symbols,
                        salts,
                        &mut exact[first..end],
                    );
                }
                assert_eq!(exact, all);
                for (slot, digest) in wide.iter().zip(&all) {
                    assert_eq!((&slot[..28], &slot[28..]), (&digest[..], &[0u8; 4][..]));
                }
            }
        }
        leaves::<48, 8, 64>();
        leaves::<64, 0, 128>();
        leaves::<512, 16, 576>();
        leaves::<512, 56, 576>();
        leaves::<960, 16, 1024>();
        leaves::<512, 57, 640>();

        let separator = separator(77, 3);
        let children: Vec<[u8; 28]> = (0..77u8).map(|i| [i.wrapping_mul(37); 28]).collect();
        // Slot bytes past the digest are not hashed.
        let slots: Vec<[u8; 32]> = children
            .iter()
            .map(|c| core::array::from_fn(|b| if b < 28 { c[b] } else { 0xee }))
            .collect();
        let node = Binary28::default();
        let key = layer_key(&separator);
        let mut plain = vec![[0u8; 28]; 39];
        node.hash_vertices_into(&separator, &children, &mut plain);
        let (mut wide, mut exact) = (vec![[0xffu8; 32]; 39], vec![[0xffu8; 28]; 39]);
        node.hash_vertex_slots_into_keyed(&key, &separator, &slots, &mut wide);
        node.hash_vertex_slots_into_keyed(&key, &separator, &children, &mut exact);
        assert_eq!(exact, plain);
        for (slot, digest) in wide.iter().zip(&plain) {
            assert_eq!((&slot[..28], &slot[28..]), (&digest[..], &[0u8; 4][..]));
        }
    }

    /// Rows given as bytes with a run-time length hash to the digests of
    /// the leaf type of that length, for aligned and unaligned rows, salted
    /// and unsalted, and odd shapes are refused with an error.
    #[test]
    fn row_leaves_match_the_typed_leaf() {
        fn check<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>() {
            let separator = separator(64, 6);
            let symbols: Vec<[u8; SYMBOL]> = (0..37usize)
                .map(|i| core::array::from_fn(|b| (i * 31 + b * 7) as u8))
                .collect();
            let salts: Vec<[u8; SALT]> = (0..37usize).map(|i| [!(i as u8); SALT]).collect();
            let typed = Blake3Leaf::<SYMBOL, SALT, 28, ENCODED>::default()
                .hash_layer(&separator, &symbols, &salts);
            let key = layer_key(&separator);
            for run in [37, 21, 3] {
                let mut slots = vec![[0xffu8; 32]; 37];
                for first in (0..37).step_by(run) {
                    let end = 37.min(first + run);
                    hash_row_leaves_into_slots::<28, 32>(
                        &key,
                        &separator.starting_at(first),
                        symbols[first..end].as_flattened(),
                        SYMBOL,
                        salts[first..end].as_flattened(),
                        SALT,
                        &mut slots[first..end],
                    )
                    .unwrap();
                }
                for (slot, digest) in slots.iter().zip(&typed) {
                    assert_eq!((&slot[..28], &slot[28..]), (&digest[..], &[0u8; 4][..]));
                }
            }
        }
        check::<48, 8, 64>();
        check::<64, 0, 128>();
        check::<512, 0, 576>();
        check::<512, 16, 576>();
        check::<512, 32, 576>();
        check::<512, 24, 576>();
        check::<960, 16, 1024>();
        check::<500, 16, 576>();
        check::<1000, 16, 1024>();

        let separator = separator(64, 6);
        let key = layer_key(&separator);
        let mut out = [[0u8; 32]; 2];
        let hash = |rows: &[u8], row_len, salts: &[u8], salt_len, out: &mut [[u8; 32]]| {
            hash_row_leaves_into_slots::<28, 32>(
                &key, &separator, rows, row_len, salts, salt_len, out,
            )
        };
        assert_eq!(
            hash(&[0; 2034], 1017, &[], 0, &mut out),
            Err(RowShapeError::RowLength {
                row_len: 1017,
                salt_len: 0
            })
        );
        assert_eq!(
            hash(&[], 0, &[], 0, &mut out),
            Err(RowShapeError::RowLength {
                row_len: 0,
                salt_len: 0
            })
        );
        assert_eq!(
            hash(&[0; 127], 64, &[], 0, &mut out),
            Err(RowShapeError::BufferLength)
        );
        assert_eq!(
            hash(&[0; 128], 64, &[0; 3], 2, &mut out),
            Err(RowShapeError::BufferLength)
        );
        assert_eq!(hash(&[0; 2032], 1016, &[], 0, &mut out), Ok(()));
    }

    /// `commit_blocks` gives the commitment and trapdoor of `commit_based`,
    /// whatever the block length and the order of the blocks, and reports a
    /// block that was skipped or misused.
    /// Blocks hashed from several threads, out of order, one of them twice:
    /// the groups' levels are hashed by whichever thread completes a group,
    /// and the tree is that of `commit_rows`.
    #[test]
    fn commit_blocks_from_threads_equals_commit_rows() {
        extern crate std;
        let row_len = 64;
        let config =
            Blake3RowsConfig::<&[u8], 16>::arity2(&[1; 32], &[2; 32], 12, 1, row_len).unwrap();
        let tree = config.tree().unwrap();
        let rows: Vec<u8> = (0..4096 * row_len)
            .map(|i| (i * 11 + i / 64) as u8)
            .collect();
        let salts: Vec<[u8; 16]> = (0..4096usize).map(|i| [(i * 3) as u8; 16]).collect();
        let whole = tree.commit_rows(&rows, salts.clone()).unwrap();
        let layers = |t: &crate::Trapdoor<_, collection28::Layer>| -> Vec<Vec<Digest28>> {
            t.layers.iter().cloned().map(Into::into).collect()
        };
        for block_len in [1usize, 16, 256, 2048, 4096] {
            let (blocks, ()) = tree
                .commit_blocks(4096, block_len, salts.clone(), |blocks| {
                    let mut shares: Vec<Vec<_>> = (0..4).map(|_| Vec::new()).collect();
                    for block in blocks.into_iter().rev() {
                        shares[(block.index() * 7 + block.index() / 3) % 4].push(block);
                    }
                    let rows = &rows;
                    std::thread::scope(|scope| {
                        for share in shares {
                            scope.spawn(move || {
                                for mut block in share {
                                    let range = block.range();
                                    let bytes = &rows[range.start * row_len..range.end * row_len];
                                    if block.index() % 5 == 0 {
                                        // A wrong buffer first, then the right one.
                                        block.hash(&bytes[1..]);
                                        let other = vec![0xa5u8; bytes.len()];
                                        block.hash(&other);
                                    }
                                    block.hash(bytes);
                                }
                            });
                        }
                    });
                })
                .unwrap();
            assert_eq!(blocks.commitment, whole.commitment, "block_len {block_len}");
            assert_eq!(layers(&blocks.trapdoor), layers(&whole.trapdoor));
        }
    }

    #[test]
    fn commit_blocks_reusing_equals_commit_blocks() {
        let row_len = 64;
        let config =
            Blake3RowsConfig::<&[u8], 16>::arity2(&[1; 32], &[2; 32], 10, 1, row_len).unwrap();
        let tree = config.tree().unwrap();
        let message = |seed: usize| -> Vec<u8> {
            (0..1024 * row_len).map(|i| (i * 7 + seed) as u8).collect()
        };
        let salts = |seed: usize| -> Vec<[u8; 16]> {
            (0..1024usize).map(|i| [(i + seed) as u8; 16]).collect()
        };
        let commit = |seed: usize, spent| {
            let rows = message(seed);
            tree.commit_blocks_reusing(1024, 64, salts(seed), spent, |blocks| {
                for mut block in blocks {
                    let range = block.range();
                    block.hash(&rows[range.start * row_len..range.end * row_len]);
                }
            })
            .unwrap()
            .0
        };
        let layers = |t: &crate::Trapdoor<_, collection28::Layer>| -> Vec<Vec<Digest28>> {
            t.layers.iter().cloned().map(Into::into).collect()
        };
        let fresh = commit(2, Vec::new());
        // Storage full of another message's digests, then storage of other
        // lengths (dropped), then the leaf layer alone.
        let other = commit(1, Vec::new()).trapdoor.layers;
        let reused = commit(2, other);
        assert_eq!(reused.commitment, fresh.commitment);
        assert_eq!(layers(&reused.trapdoor), layers(&fresh.trapdoor));
        let odd = vec![
            vec![[0xffu8; 28]; 1000].into(),
            vec![[0xffu8; 28]; 3].into(),
        ];
        let from_odd = commit(2, odd);
        assert_eq!(layers(&from_odd.trapdoor), layers(&fresh.trapdoor));
        let leaves_only = vec![vec![[0xffu8; 28]; 1024].into()];
        let from_leaves = commit(2, leaves_only);
        assert_eq!(layers(&from_leaves.trapdoor), layers(&fresh.trapdoor));
        // A block left unhashed still fails: stale digests never get out.
        let stale = commit(1, Vec::new()).trapdoor.layers;
        let skipped = tree.commit_blocks_reusing(1024, 64, salts(2), stale, |blocks| {
            let rows = message(2);
            for mut block in blocks.into_iter().skip(1) {
                let range = block.range();
                block.hash(&rows[range.start * row_len..range.end * row_len]);
            }
        });
        assert!(matches!(
            skipped,
            Err(BlockCommitError::BlockNotHashed { block: 0 })
        ));
    }

    #[test]
    fn commit_blocks_equals_commit_based() {
        let leaf = Blake3Leaf::<64, 16, 28, 128>::default();
        let symbols: Vec<[u8; 64]> = (0..768usize)
            .map(|i| core::array::from_fn(|b| (i * 13 + b) as u8))
            .collect();
        let salts: Vec<[u8; 16]> = (0..768usize).map(|i| [(i % 251) as u8; 16]).collect();
        // 768 = 3 * 2^8 leaves under a cap of 3.
        let config = Blake3BasedConfig::arity2(&[1; 32], &[2; 32], 8, 3, leaf);
        let tree = config.tree().unwrap();
        let whole = tree
            .commit_based::<_, Vec<Digest28>>(&symbols, &salts)
            .unwrap();
        for block_len in [1, 2, 64, 256] {
            let (blocks, count) = tree
                .commit_blocks(768, block_len, salts.clone(), |blocks| {
                    let count = blocks.len();
                    // Last block first.
                    for mut block in blocks.into_iter().rev() {
                        assert_eq!(block.range().start, block.index() * block_len);
                        assert_eq!(block.len(), block_len);
                        block.hash(&symbols[block.range()]);
                    }
                    count
                })
                .unwrap();
            assert_eq!(count, 768 / block_len);
            assert_eq!(blocks.commitment, whole.commitment);
            assert_eq!(blocks.trapdoor.salts, whole.trapdoor.salts);
            let layers = |t: &crate::Trapdoor<_, collection28::Layer>| -> Vec<Vec<Digest28>> {
                t.layers.iter().cloned().map(Into::into).collect()
            };
            assert_eq!(layers(&blocks.trapdoor), layers(&whole.trapdoor));
            let opening = tree
                .open_based(&[symbols[5], symbols[700]], &blocks.trapdoor, &[5, 700])
                .unwrap();
            assert!(tree.verify_based(&whole.commitment, 768, &[5, 700], &opening));
        }
        let commit = |block_len, salts: Vec<[u8; 16]>, skip: usize, short: usize| {
            tree.commit_blocks(768, block_len, salts, |blocks| {
                for mut block in blocks {
                    if block.index() == short {
                        block.hash(&symbols[..1]);
                    } else if block.index() != skip {
                        block.hash(&symbols[block.range()]);
                    }
                }
            })
            .map(|_| ())
        };
        assert_eq!(
            commit(64, salts.clone(), 3, usize::MAX),
            Err(BlockCommitError::BlockNotHashed { block: 3 })
        );
        assert_eq!(
            commit(64, salts.clone(), usize::MAX, 2),
            Err(BlockCommitError::SymbolCount { block: 2 })
        );
        assert_eq!(
            commit(48, salts.clone(), usize::MAX, usize::MAX),
            Err(BlockCommitError::BlockLength)
        );
        assert_eq!(
            commit(512, salts.clone(), usize::MAX, usize::MAX),
            Err(BlockCommitError::BlockLength)
        );
        assert_eq!(
            commit(64, salts[..700].to_vec(), usize::MAX, usize::MAX),
            Err(BlockCommitError::Tree(TreeError::LengthMismatch))
        );
        // An octal tree has no binary levels for a block to span.
        let octal = Blake3BasedConfig::arity8(&[1; 32], &[2; 32], 3, 1, leaf);
        let result = octal
            .tree()
            .unwrap()
            .commit_blocks(512, 64, salts[..512].to_vec(), |_| ());
        assert_eq!(result.map(|_| ()), Err(BlockCommitError::BlockLength));
    }

    /// The keyed vertex entry gives the digests of `hash_vertices_into`.
    #[test]
    fn keyed_vertices_match() {
        let separator = separator(77, 3);
        let children: Vec<[u8; 28]> = (0..38u8).map(|i| [i; 28]).collect();
        let node = Binary28::default();
        let (mut plain, mut keyed) = (vec![[0u8; 28]; 19], vec![[0u8; 28]; 19]);
        node.hash_vertices_into(&separator, &children, &mut plain);
        node.hash_vertices_into_keyed(&layer_key(&separator), &separator, &children, &mut keyed);
        assert_eq!(plain, keyed);
    }

    fn data(len: usize) -> (Vec<[u8; 48]>, Vec<[u8; 8]>) {
        (
            (0..len).map(|i| [(i % 251) as u8; 48]).collect(),
            (0..len).map(|i| [(i % 13) as u8; 8]).collect(),
        )
    }

    /// Streaming leaf hashing plus `commit_leaf_digests` equals `commit_based`,
    /// and openings verify, on ragged and capped shapes (including 9·2^k).
    #[test]
    fn streamed_commit_matches_and_opens() {
        for (arity, depth, cap_width, lens) in [
            (
                Arity::Two,
                9usize,
                9usize,
                &[1usize, 2, 3, 100, 2303, 2304, 4607, 4608][..],
            ),
            (Arity::Four, 3, 2, &[1, 5, 63, 64, 65, 127, 128][..]),
            (Arity::Eight, 2, 1, &[1, 9, 63, 64][..]),
        ] {
            let leaf = Blake3Leaf::<48, 8, 28, 64>::default();
            let config =
                Blake3BasedConfig::new(&[1; 32], &[2; 32], arity, depth, cap_width, leaf, false);
            let tree = config.tree().unwrap();
            for &len in lens {
                let (symbols, salts) = data(len);
                let whole = tree
                    .commit_based::<_, Vec<Digest28>>(&symbols, &salts)
                    .unwrap();

                let mut leaves = vec![[0u8; 28]; len];
                for (block, out) in leaves.chunks_mut(100).enumerate() {
                    let first = 100 * block;
                    let end = first + out.len();
                    tree.hash_leaves_into(
                        len,
                        first,
                        &symbols[first..end],
                        &salts[first..end],
                        out,
                    )
                    .unwrap();
                }
                let streamed = tree
                    .commit_leaf_digests::<Vec<Digest28>>(leaves.into(), salts.clone())
                    .unwrap();
                assert_eq!(streamed.commitment, whole.commitment);
                assert!(streamed.commitment.len() <= cap_width);

                let q: Vec<usize> = [0, len / 3, len / 2, len - 1]
                    .into_iter()
                    .collect::<alloc::collections::BTreeSet<_>>()
                    .into_iter()
                    .collect();
                let values: Vec<[u8; 48]> = q.iter().map(|&i| symbols[i]).collect();
                let opening = tree.open_based(&values, &streamed.trapdoor, &q).unwrap();
                assert!(tree.verify_based(&streamed.commitment, len, &q, &opening));
                let mut bad = opening;
                bad.values[0][0] ^= 1;
                assert!(!tree.verify_based(&streamed.commitment, len, &q, &bad));
            }
        }
    }

    /// A layer large enough to be split across tasks hashes to the same digests.
    #[test]
    fn large_layers_match_single_vertices() {
        let separator = separator(5000, 2);
        let children: Vec<[u8; 28]> = (0..5001u32)
            .map(|i| core::array::from_fn(|b| (i as usize * 31 + b) as u8))
            .collect();
        let digests = Binary28::default().hash_layer(&separator, &children);
        for vertex in [0usize, 1, 511, 512, 1023, 1024, 2499, 2500] {
            let own = &children[2 * vertex..children.len().min(2 * vertex + 2)];
            let mut one = [[0u8; 28]; 1];
            Binary28::default().hash_vertices_into(&separator.starting_at(vertex), own, &mut one);
            assert_eq!(digests[vertex], one[0], "vertex {vertex}");
        }
    }

    /// A caller hashes the bottom levels block by block and the tree resumes
    /// above them: same commitment, and the openings verify.
    #[test]
    fn resumes_above_caller_hashed_levels() {
        let (depth, cap_width, len) = (9usize, 9usize, 9usize << 9);
        let leaf = Blake3Leaf::<64, 8, 28, 128>::default();
        let config =
            Blake3BasedConfig::new(&[1; 32], &[2; 32], Arity::Two, depth, cap_width, leaf, true);
        let tree = config.tree().unwrap();
        let symbols: Vec<[u8; 64]> = (0..len).map(|i| [(i % 251) as u8; 64]).collect();
        let salts: Vec<[u8; 8]> = (0..len).map(|i| [(i % 13) as u8; 8]).collect();
        let whole = tree
            .commit_based::<_, Vec<Digest28>>(&symbols, &salts)
            .unwrap();

        const BLOCK_LEAVES: usize = 64;
        let mut leaves = vec![[0u8; 28]; len];
        let mut l1 = vec![[0u8; 28]; len / 2];
        let mut l2 = vec![[0u8; 28]; len / 4];
        for block in 0..len / BLOCK_LEAVES {
            let first = block * BLOCK_LEAVES;
            let end = first + BLOCK_LEAVES;
            tree.hash_leaves_into(
                len,
                first,
                &symbols[first..end],
                &salts[first..end],
                &mut leaves[first..end],
            )
            .unwrap();
            config.binary().hash_vertices_into(
                &tree.level_separator(len, depth - 1).starting_at(first / 2),
                &leaves[first..end],
                &mut l1[first / 2..end / 2],
            );
            config.binary().hash_vertices_into(
                &tree.level_separator(len, depth - 2).starting_at(first / 4),
                &l1[first / 2..end / 2],
                &mut l2[first / 4..end / 4],
            );
        }
        let resumed = tree
            .commit_leaf_digests_above::<Vec<Digest28>>(
                leaves.into(),
                vec![l1.into(), l2.into()],
                salts.clone(),
            )
            .unwrap();
        assert_eq!(resumed.commitment, whole.commitment);
        let q = [0usize, 63, 64, 1000, len - 1];
        let values: Vec<[u8; 64]> = q.iter().map(|&i| symbols[i]).collect();
        let opening = tree.open_based(&values, &resumed.trapdoor, &q).unwrap();
        assert!(tree.verify_based(&resumed.commitment, len, &q, &opening));

        // A lower layer of the wrong width is refused.
        let bad = tree.commit_leaf_digests_above::<Vec<Digest28>>(
            vec![[0u8; 28]; len].into(),
            vec![vec![[0u8; 28]; len / 2 - 1].into()],
            salts,
        );
        assert!(matches!(bad, Err(TreeError::Trapdoor)));
    }

    /// The non-hiding presets commit, open and verify over 28-byte symbols.
    #[test]
    fn non_hiding_presets_round_trip() {
        let message: Vec<Digest28> = (0..100usize).map(|i| [i as u8; 28]).collect();
        for config in [
            Blake3Config::arity2(&[1; 32], &[2; 32], 7, 1),
            Blake3Config::arity8(&[1; 32], &[2; 32], 3, 1),
        ] {
            let tree = config.tree().unwrap();
            let committed = tree
                .commit_direct::<Vec<Digest28>>(&message.clone().into())
                .unwrap();
            let opening = tree
                .open_direct(message.clone(), &committed.trapdoor, &[0, 57, 99])
                .unwrap();
            assert!(tree.verify_direct(&committed.commitment, 100, &[0, 57, 99], &opening));
            assert!(!tree.verify_direct(&committed.commitment, 99, &[0, 57], &opening));
        }
    }

    /// The run-time-row tree commits to the cap and trapdoor of the typed
    /// tree over the same rows and salts, by every commit entry, and each
    /// tree verifies the other's openings: rows hashed where they lie and
    /// staged, salted and unsalted, on one thread and on the pool.
    #[test]
    fn rows_tree_equals_the_typed_tree() {
        fn check<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>(log: usize) {
            let n = 1usize << log;
            let symbols: Vec<[u8; SYMBOL]> = (0..n)
                .map(|i| core::array::from_fn(|b| (i * 31 + b * 7) as u8))
                .collect();
            let salts: Vec<[u8; SALT]> = (0..n).map(|i| [!(i as u8); SALT]).collect();
            let leaf = Blake3Leaf::<SYMBOL, SALT, 28, ENCODED>::default();
            let typed_config = Blake3BasedConfig::arity2(&[1; 32], &[2; 32], log, 1, leaf);
            let typed = typed_config.tree().unwrap();
            let whole = typed
                .commit_based::<_, Vec<Digest28>>(&symbols, &salts)
                .unwrap();
            let layers = |t: &crate::Trapdoor<_, collection28::Layer>| -> Vec<Vec<Digest28>> {
                t.layers.iter().cloned().map(Into::into).collect()
            };

            let flat = symbols.as_flattened();
            let slices: Vec<&[u8]> = flat.chunks(SYMBOL).collect();
            let positions = [0, n / 3, n - 1];
            let opened: Vec<&[u8]> = positions.iter().map(|&i| slices[i]).collect();
            for serial in [false, true] {
                let config = Blake3RowsConfig::<&[u8], SALT>::new(
                    &[1; 32],
                    &[2; 32],
                    Arity::Two,
                    log,
                    1,
                    SYMBOL,
                    serial,
                )
                .unwrap();
                let tree = config.tree().unwrap();
                assert_eq!((config.row_len(), tree.row_len()), (SYMBOL, SYMBOL));
                let based = tree
                    .commit_based::<_, Vec<Digest28>>(&slices, &salts)
                    .unwrap();
                let rows = tree.commit_rows(flat, salts.clone()).unwrap();
                let block_len = 1 << (log / 2);
                let (blocks, ()) = tree
                    .commit_blocks(n, block_len, salts.clone(), |blocks| {
                        for mut block in blocks.into_iter().rev() {
                            assert_eq!(block.len(), block_len);
                            let range = block.range();
                            block.hash(&flat[range.start * SYMBOL..range.end * SYMBOL]);
                        }
                    })
                    .unwrap();
                for committed in [&based, &rows, &blocks] {
                    assert_eq!(committed.commitment, whole.commitment);
                    assert_eq!(committed.trapdoor.salts, whole.trapdoor.salts);
                    assert_eq!(layers(&committed.trapdoor), layers(&whole.trapdoor));
                }

                // Each tree accepts the other's opening.
                let opening = tree
                    .open_based(&opened, &rows.trapdoor, &positions)
                    .unwrap();
                assert!(tree.verify_based(&whole.commitment, n, &positions, &opening));
                let as_typed = crate::Opening {
                    values: positions.iter().map(|&i| symbols[i]).collect::<Vec<_>>(),
                    salts: opening.salts.clone(),
                    coset: opening.coset.clone(),
                };
                assert!(typed.verify_based(&whole.commitment, n, &positions, &as_typed));
                let from_typed = typed
                    .open_based(&as_typed.values, &whole.trapdoor, &positions)
                    .unwrap();
                let as_rows = crate::Opening {
                    values: opened.clone(),
                    salts: from_typed.salts,
                    coset: from_typed.coset,
                };
                assert!(tree.verify_based(&whole.commitment, n, &positions, &as_rows));

                // A changed row, and a row of another length, are refused.
                let mut changed = slices[positions[1]].to_vec();
                changed[SYMBOL - 1] ^= 1;
                let mut bad = as_rows.clone();
                bad.values[1] = &changed;
                assert!(!tree.verify_based(&whole.commitment, n, &positions, &bad));
                bad.values[1] = &slices[positions[1]][..SYMBOL - 1];
                assert!(!tree.verify_based(&whole.commitment, n, &positions, &bad));
            }
        }
        // 2^11 rows: more than the pool splits at.
        check::<64, 0, 128>(11);
        check::<64, 16, 128>(11);
        check::<100, 16, 128>(11);
        check::<512, 32, 576>(5);
        check::<500, 8, 576>(5);
        check::<1016, 0, 1024>(3);
    }

    /// Rows that do not fit the tree are errors, never panics.
    #[test]
    fn rows_tree_refuses_wrong_shapes() {
        type Config = Blake3RowsConfig<Vec<u8>, 16>;
        for row_len in [0, 1001, usize::MAX] {
            assert_eq!(
                Config::arity2(&[1; 32], &[2; 32], 3, 1, row_len).err(),
                Some(RowShapeError::RowLength {
                    row_len,
                    salt_len: 16
                })
            );
        }
        assert!(Config::arity8(&[1; 32], &[2; 32], 1, 1, 1000).is_ok());

        let config = Config::arity2(&[1; 32], &[2; 32], 3, 1, 40).unwrap();
        let tree = config.tree().unwrap();
        let salts = vec![[9u8; 16]; 8];
        let mut rows = vec![vec![3u8; 40]; 8];
        assert!(tree.commit_based::<_, Vec<Digest28>>(&rows, &salts).is_ok());
        rows[6].push(0);
        assert!(matches!(
            tree.commit_based::<_, Vec<Digest28>>(&rows, &salts),
            Err(TreeError::LeafInput)
        ));
        // One byte moved between two rows: the total length is right.
        rows[6].pop();
        rows[2].pop();
        rows[3].push(0);
        assert!(matches!(
            tree.commit_based::<_, Vec<Digest28>>(&rows, &salts),
            Err(TreeError::LeafInput)
        ));

        // More rows than the tree holds, and a buffer that is not whole rows.
        let flat = vec![3u8; 8 * 40];
        assert!(matches!(
            tree.commit_rows(&flat[1..], salts.clone()),
            Err(TreeError::LengthMismatch)
        ));
        assert!(matches!(
            tree.commit_rows(&[3u8; 9 * 40], vec![[9u8; 16]; 9]),
            Err(TreeError::InvalidPlacement)
        ));
        let commit = |short: usize, skip: usize| {
            tree.commit_blocks(8, 2, salts.clone(), |blocks| {
                for mut block in blocks {
                    if block.index() == short {
                        block.hash(&flat[..79]);
                    } else if block.index() != skip {
                        block.hash(&flat[..80]);
                    }
                }
            })
            .map(|_| ())
        };
        assert_eq!(commit(usize::MAX, usize::MAX), Ok(()));
        assert_eq!(
            commit(1, usize::MAX),
            Err(BlockCommitError::RowBytes { block: 1 })
        );
        assert_eq!(
            commit(usize::MAX, 2),
            Err(BlockCommitError::BlockNotHashed { block: 2 })
        );
    }

    /// A configuration kept for `&'static [u8]` rows takes rows borrowed for
    /// a shorter time.
    #[test]
    fn rows_tree_takes_shorter_borrows() {
        fn kept() -> Blake3RowsConfig<&'static [u8], 0> {
            Blake3RowsConfig::arity2(&[1; 32], &[2; 32], 2, 1, 24).unwrap()
        }
        let config = kept();
        let tree = config.tree().unwrap();
        let local = [5u8; 4 * 24];
        let rows: Vec<&[u8]> = local.chunks(24).collect();
        let committed = tree
            .commit_based::<_, Vec<Digest28>>(&rows, &[[]; 4])
            .unwrap();
        let opening = tree
            .open_based(&rows[1..2], &committed.trapdoor, &[1])
            .unwrap();
        assert!(tree.verify_based(&committed.commitment, 4, &[1], &opening));
    }
}
