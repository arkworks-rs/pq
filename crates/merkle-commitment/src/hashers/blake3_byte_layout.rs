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

#[inline]
fn write_tag(buf: &mut [u8], index: usize, count: usize) {
    // Unreachable through a tree: these hashers report `MAX_MESSAGE_LEN` as
    // their limit, every tree constructor enforces it, and every index is
    // below the message length.
    let index = index as u64;
    assert!(index < 1 << 56, "vertex index exceeds 56 bits");
    let end = buf.len();
    buf[end - TAG..end - 1].copy_from_slice(&index.to_le_bytes()[..7]);
    buf[end - 1] = count as u8;
}

/// The tag as its eight bytes: the index in seven, then the count.
#[inline]
fn tag_bytes(index: usize, count: usize) -> [u8; TAG] {
    // Unreachable through a tree, as in `write_tag`.
    let index = index as u64;
    assert!(index < 1 << 56, "vertex index exceeds 56 bits");
    (index | (count as u64 & 0xff) << 56).to_le_bytes()
}

/// Vertices per task on the thread pool, and half the least layer worth splitting.
#[cfg(feature = "parallel")]
const TASK: usize = 512;

/// Hash the encodings `encode(first), encode(first + 1), …` on the calling
/// thread: the SIMD kernels with `hardware`, the portable code otherwise.
fn hash_serial<const E: usize, const D: usize>(
    key: &KeyedBlake3,
    first: usize,
    out: &mut [[u8; D]],
    encode: &impl Fn(usize) -> [u8; E],
) {
    #[cfg(feature = "hardware")]
    super::staging::hash_staged(
        &ark_hardware::ark_hashers::blake3::KeyedBlake3::new(key),
        first,
        out,
        encode,
    );
    #[cfg(not(feature = "hardware"))]
    super::staging::hash_staged(key, first, out, encode);
}

#[allow(unused_variables)]
fn hash_all<const E: usize, const D: usize>(
    key: &KeyedBlake3,
    out: &mut [[u8; D]],
    parallel: bool,
    encode: impl Fn(usize) -> [u8; E] + Sync,
) {
    #[cfg(feature = "parallel")]
    if parallel && out.len() >= 2 * TASK {
        use rayon::prelude::*;
        out.par_chunks_mut(TASK)
            .enumerate()
            .for_each(|(task, outs)| hash_serial(key, task * TASK, outs, &encode));
        return;
    }
    hash_serial(key, 0, out, &encode);
}

/// Hash encodings `0, 1, …` on the calling thread into slots of `W >= D`
/// bytes: `out[i][..D]` is the digest and `out[i][D..]` is zero. `fill(i,
/// buf)` writes every byte of encoding `i` to `buf`; `S` encodings are staged
/// at a time, each built where it is hashed.
fn hash_slots<const S: usize, const E: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    out: &mut [[u8; W]],
    fill: &impl Fn(usize, &mut [u8; E]),
) {
    const {
        assert!(W >= D);
    }
    #[cfg(feature = "hardware")]
    let fast = ark_hardware::ark_hashers::blake3::KeyedBlake3::new(key);
    let mut staging = [[0u8; E]; S];
    for (batch, outs) in out.chunks_mut(S).enumerate() {
        let n = outs.len();
        for (lane, staged) in staging[..n].iter_mut().enumerate() {
            fill(batch * S + lane, staged);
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
fn hash_into_slots<const E: usize, const D: usize, const W: usize>(
    key: &KeyedBlake3,
    out: &mut [[u8; W]],
    fill: impl Fn(usize, &mut [u8; E]),
) {
    if out.len() <= 4 {
        hash_slots::<4, E, D, W>(key, out, &fill);
    } else {
        hash_slots::<16, E, D, W>(key, out, &fill);
    }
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
        const {
            assert!(ARITY >= 1 && ARITY <= 255);
            assert!(ENCODED == encoded_len(ARITY * D));
        }
        self.vertices_keyed(&layer_key(separator), separator, children, out, parallel);
    }

    fn vertices_keyed(
        &self,
        key: &KeyedBlake3,
        separator: &Separator<'_, SEPARATOR_LEN>,
        children: &[[u8; D]],
        out: &mut [[u8; D]],
        parallel: bool,
    ) {
        assert_eq!(out.len(), children.len().div_ceil(ARITY));
        hash_all(key, out, parallel, |vertex| {
            let start = vertex * ARITY;
            let own = &children[start..children.len().min(start + ARITY)];
            let used = own.len() * D;
            let mut buf = [0u8; ENCODED];
            buf[..used].copy_from_slice(own.as_flattened());
            write_tag(&mut buf, separator.index(vertex), own.len());
            buf
        });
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
        const {
            assert!(ARITY >= 1 && ARITY <= 255);
            assert!(ENCODED == encoded_len(ARITY * D));
            assert!(W >= D);
        }
        assert_eq!(out.len(), children.len().div_ceil(ARITY));
        // Every vertex but possibly the last has all `ARITY` children: its
        // block is built with fixed-size copies.
        let (groups, rest) = children.as_chunks::<ARITY>();
        let (whole, last) = out.split_at_mut(groups.len());
        hash_into_slots::<ENCODED, D, W>(key, whole, |vertex, buf| {
            for (place, child) in buf.as_chunks_mut::<D>().0.iter_mut().zip(&groups[vertex]) {
                place.copy_from_slice(&child[..D]);
            }
            buf[ARITY * D..ENCODED - TAG].fill(0);
            buf[ENCODED - TAG..].copy_from_slice(&tag_bytes(separator.index(vertex), ARITY));
        });
        hash_into_slots::<ENCODED, D, W>(key, last, |_, buf| {
            for (place, child) in buf.as_chunks_mut::<D>().0.iter_mut().zip(rest) {
                place.copy_from_slice(&child[..D]);
            }
            buf[rest.len() * D..ENCODED - TAG].fill(0);
            buf[ENCODED - TAG..]
                .copy_from_slice(&tag_bytes(separator.index(groups.len()), rest.len()));
        });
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
        const {
            assert!(ENCODED == encoded_len(SYMBOL + SALT));
        }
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
        assert!(symbols.len() == out.len() && salts.len() == out.len());
        hash_all(key, out, parallel, |leaf| {
            let mut buf = [0u8; ENCODED];
            buf[..SYMBOL].copy_from_slice(&symbols[leaf]);
            buf[SYMBOL..SYMBOL + SALT].copy_from_slice(&salts[leaf]);
            write_tag(&mut buf, separator.index(leaf), 1);
            buf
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
        const {
            assert!(ENCODED == encoded_len(SYMBOL + SALT));
            assert!(W >= D);
        }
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
        hash_into_slots::<ENCODED, D, W>(key, out, |leaf, buf| {
            buf[..SYMBOL].copy_from_slice(&symbols[leaf]);
            buf[SYMBOL..SYMBOL + SALT].copy_from_slice(&salts[leaf]);
            buf[SYMBOL + SALT..ENCODED - TAG].fill(0);
            buf[ENCODED - TAG..].copy_from_slice(&tag_bytes(separator.index(leaf), 1));
        });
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
}
