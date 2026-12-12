//! Ready-made SHA-256 hashers and a one-call tree configuration.
//!
//! The byte layout every hash absorbs is fixed here, by the library, at the
//! 128-bit security level (32-byte ids, 83-byte separators, 32-byte digests):
//!
//! ```text
//! internal vertex:  separator ‖ child_0 ‖ … ‖ child_{k-1} ‖ 0^{32·(arity-k)}
//! leaf:             separator ‖ symbol
//! salted leaf:      separator ‖ salt ‖ symbol
//! separator:        pid(32) ‖ sid(32) ‖ n(8, LE) ‖ level(2, LE) ‖ index(8, LE) ‖ k(1)
//! ```
//!
//! `k` is the number of genuine children, so a padded vertex never collides
//! with a full one. Each encoding has a fixed length, hashed with plain
//! SHA-256 (FIPS 180-4).
//!
//! ```
//! use ark_mc::hashers::sha256_byte_layout::{Arity, Digest, Sha256Config};
//!
//! let config = Sha256Config::new(&[1; 32], &[2; 32], Arity::Two, 10, 1);
//! let tree = config.tree().unwrap();
//! let message: Vec<Digest> = (0..700u32).map(|i| [i as u8; 32]).collect();
//!
//! let committed = tree.commit_direct::<Vec<Digest>>(&message.clone().into()).unwrap();
//! let opening = tree.open_direct(message.clone(), &committed.trapdoor, &[3, 699]).unwrap();
//! assert!(tree.verify_direct(&committed.commitment, 700, &[3, 699], &opening));
//! // The message length is part of every separator.
//! assert!(!tree.verify_direct(&committed.commitment, 701, &[3, 699], &opening));
//! ```
use crate::tree::{Tree, TreeError};
use crate::{
    BasedLeafLayer, DirectLeafLayer, Floorplan, InternalLayerHasher, LeafLayerHasher, MinHashes,
    Separator,
};
use alloc::{vec, vec::Vec};
use ark_hashers::Sha256SharedPrefix;

/// Separator length at the 128-bit security level.
pub const SEPARATOR_LEN: usize = crate::separator_len_bytes(16);
/// SHA-256 digest length.
pub const DIGEST_LEN: usize = 32;
/// A SHA-256 digest.
pub type Digest = [u8; DIGEST_LEN];

/// `out[i] = SHA-256(encoding_i)`, where `encode(i)` returns
/// `encoding_i` and every encoding begins with the separator's first 64 bytes
/// (`pid ‖ sid`). That block is absorbed once, so a binary vertex costs two
/// compressions instead of three.
///
/// With the `hardware` feature, on a CPU that has SHA instructions, the
/// digests come from `ark-hardware`; otherwise from `ark-hashers`. They are
/// the same either way; the layout tests below check them against plain
/// SHA-256.
fn hash_all<const ENCODED: usize>(
    separator: &Separator<'_, SEPARATOR_LEN>,
    out: &mut [Digest],
    encode: impl Fn(usize) -> [u8; ENCODED],
) {
    // The closure borrows the bytes, not the separator: Aeneas does not
    // translate closures that capture a reference to a borrowing struct.
    let layer_bytes = separator.layer_bytes();
    let prefix: [u8; 64] = core::array::from_fn(|i| layer_bytes[i]);
    #[cfg(feature = "hardware")]
    if let Some(hasher) =
        ark_hardware::ark_hashers::sha256::Sha256SharedPrefix::<ENCODED>::new(&prefix)
    {
        return super::staging::hash_staged(&hasher, 0, out, &encode);
    }
    super::staging::hash_staged(
        &Sha256SharedPrefix::<ENCODED>::new(&prefix),
        0,
        out,
        &encode,
    );
}

/// `slot[83 + 32 i .. 83 + 32 (i + 1)] = children[i]`: the children laid end
/// to end after the separator. Child by child rather than `as_flattened`,
/// and outside the closure, for the Lean extraction (which has no model of
/// `as_flattened` and does not translate loops inside closures).
#[allow(clippy::needless_range_loop)]
fn write_children<const ENCODED: usize>(slot: &mut [u8; ENCODED], children: &[Digest]) {
    for child in 0..children.len() {
        let at = SEPARATOR_LEN + child * DIGEST_LEN;
        slot[at..at + DIGEST_LEN].copy_from_slice(&children[child]);
    }
}

/// An internal hasher of the given arity over 32-byte children.
///
/// `ENCODED` must equal `83 + 32 * ARITY`; use the aliases
/// [`Sha256Binary`], [`Sha256Ternary`], [`Sha256Quaternary`], [`Sha256Octal`].
#[derive(Clone, Copy, Debug, Default)]
pub struct Sha256Node<const ARITY: usize, const ENCODED: usize>;

pub type Sha256Binary = Sha256Node<2, 147>;
pub type Sha256Ternary = Sha256Node<3, 179>;
pub type Sha256Quaternary = Sha256Node<4, 211>;
pub type Sha256Octal = Sha256Node<8, 339>;

impl<const ARITY: usize, const ENCODED: usize> InternalLayerHasher<SEPARATOR_LEN>
    for Sha256Node<ARITY, ENCODED>
{
    type Input = [Digest];
    type Output = Vec<Digest>;

    fn arity(&self) -> usize {
        ARITY
    }

    // The separator holds a 64-bit index. Written out rather than inherited:
    // Aeneas mistranslates a call to an inherited default method.
    fn max_message_len(&self) -> usize {
        usize::MAX
    }

    fn hash_layer(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        input: &[Digest],
    ) -> Vec<Digest> {
        const {
            assert!(ARITY >= 1 && ARITY <= 255);
            assert!(ENCODED == SEPARATOR_LEN + ARITY * DIGEST_LEN);
        }
        let mut digests = vec![[0u8; DIGEST_LEN]; input.len().div_ceil(ARITY)];
        // The closure owns a copy of the separator (see `hash_all`).
        let separator = *separator;
        hash_all(&separator, &mut digests, move |vertex| {
            let start = vertex * ARITY;
            let children = &input[start..core::cmp::min(input.len(), start + ARITY)];
            // zero past the genuine children
            let mut slot = [0u8; ENCODED];
            slot[..SEPARATOR_LEN].copy_from_slice(&separator.for_node(vertex, children.len()));
            write_children(&mut slot, children);
            slot
        });
        digests
    }
}

/// A binding-only leaf hasher over `SYMBOL`-byte symbols.
/// `ENCODED` must equal `83 + SYMBOL`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Sha256Leaf<const SYMBOL: usize, const ENCODED: usize>;

impl<const SYMBOL: usize, const ENCODED: usize> LeafLayerHasher<SEPARATOR_LEN>
    for Sha256Leaf<SYMBOL, ENCODED>
{
    type InputLayer = Vec<[u8; SYMBOL]>;
    type OutputLayer = Vec<Digest>;
    type Salt = ();

    fn hash_layer(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        input: &Vec<[u8; SYMBOL]>,
        salts: &[()],
    ) -> Vec<Digest> {
        const {
            assert!(ENCODED == SEPARATOR_LEN + SYMBOL);
        }
        let len = input.len().min(salts.len());
        let mut digests = vec![[0u8; DIGEST_LEN]; len];
        crate::LeafRangeHasher::hash_leaves_into(
            self,
            separator,
            &input[..len],
            &salts[..len],
            &mut digests,
        );
        digests
    }
}

impl<const SYMBOL: usize, const ENCODED: usize> crate::LeafRangeHasher<SEPARATOR_LEN>
    for Sha256Leaf<SYMBOL, ENCODED>
{
    type Symbol = [u8; SYMBOL];
    type Digest = Digest;

    fn hash_leaves_into(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        _salts: &[()],
        out: &mut [Digest],
    ) {
        const {
            assert!(ENCODED == SEPARATOR_LEN + SYMBOL);
        }
        hash_all(separator, out, |leaf| {
            let mut slot = [0u8; ENCODED];
            slot[..SEPARATOR_LEN].copy_from_slice(&separator.for_node(leaf, 1));
            slot[SEPARATOR_LEN..].copy_from_slice(&symbols[leaf]);
            slot
        });
    }
}

/// A salted leaf hasher over `SYMBOL`-byte symbols with `SALT`-byte salts.
/// `ENCODED` must equal `83 + SALT + SYMBOL`. Sample salts uniformly for hiding.
#[derive(Clone, Copy, Debug, Default)]
pub struct Sha256SaltedLeaf<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>;

impl<const SYMBOL: usize, const SALT: usize, const ENCODED: usize> LeafLayerHasher<SEPARATOR_LEN>
    for Sha256SaltedLeaf<SYMBOL, SALT, ENCODED>
{
    type InputLayer = Vec<[u8; SYMBOL]>;
    type OutputLayer = Vec<Digest>;
    type Salt = [u8; SALT];

    fn hash_layer(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        input: &Vec<[u8; SYMBOL]>,
        salts: &[[u8; SALT]],
    ) -> Vec<Digest> {
        const {
            assert!(ENCODED == SEPARATOR_LEN + SALT + SYMBOL);
        }
        let len = input.len().min(salts.len());
        let mut digests = vec![[0u8; DIGEST_LEN]; len];
        crate::LeafRangeHasher::hash_leaves_into(
            self,
            separator,
            &input[..len],
            &salts[..len],
            &mut digests,
        );
        digests
    }
}

impl<const SYMBOL: usize, const SALT: usize, const ENCODED: usize>
    crate::LeafRangeHasher<SEPARATOR_LEN> for Sha256SaltedLeaf<SYMBOL, SALT, ENCODED>
{
    type Symbol = [u8; SYMBOL];
    type Digest = Digest;

    fn hash_leaves_into(
        &self,
        separator: &Separator<'_, SEPARATOR_LEN>,
        symbols: &[[u8; SYMBOL]],
        salts: &[[u8; SALT]],
        out: &mut [Digest],
    ) {
        assert!(symbols.len() == out.len() && salts.len() == out.len());
        hash_all(separator, out, |leaf| {
            let mut slot = [0u8; ENCODED];
            slot[..SEPARATOR_LEN].copy_from_slice(&separator.for_node(leaf, 1));
            slot[SEPARATOR_LEN..SEPARATOR_LEN + SALT].copy_from_slice(&salts[leaf]);
            slot[SEPARATOR_LEN + SALT..].copy_from_slice(&symbols[leaf]);
            slot
        });
    }
}

crate::layer_collections! {
    #[derive(Clone, Copy, Debug, Default)]
    pub mod collection<SEPARATOR_LEN> {
        alphabets { Digests: [u8; 32] }
        hashers { binary: Sha256Binary, quaternary: Sha256Quaternary, octal: Sha256Octal }
        adapters {}
    }
}

impl From<collection::Layer> for Vec<Digest> {
    fn from(layer: collection::Layer) -> Self {
        let collection::Layer::Digests(values) = layer;
        values
    }
}

pub use super::{Arity, Rows};

fn hasher_key(arity: Arity) -> collection::HasherKey {
    match arity {
        Arity::Two => collection::HasherKey::binary,
        Arity::Four => collection::HasherKey::quaternary,
        Arity::Eight => collection::HasherKey::octal,
    }
}

/// Non-hiding: a uniform SHA-256 tree directly over 32-byte symbols, with no
/// salts. Owns everything a [`Tree`] borrows.
#[derive(Clone, Debug)]
pub struct Sha256Config {
    collection: collection::Collection,
    floorplan: Floorplan<collection::AdapterKey, collection::HasherKey>,
    protocol_id: [u8; 32],
    session_id: [u8; 32],
    cap_width: usize,
}

/// The tree a [`Sha256Config`] configures: direct over 32-byte symbols, with
/// the cheapest valid placement for each message length.
pub type Sha256Tree<'a> =
    Tree<'a, SEPARATOR_LEN, collection::Collection, DirectLeafLayer<Vec<Digest>>, MinHashes>;

impl Sha256Config {
    /// `depth` levels of the given arity under a cap of up to `cap_width`
    /// digests. Capacity is `cap_width * arity^depth` symbols. Distinct uses
    /// must use distinct `(protocol_id, session_id)` pairs.
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
    ) -> Self {
        let hasher = hasher_key(arity);
        Self {
            collection: collection::Collection::default(),
            floorplan: Floorplan::new(vec![(collection::AdapterKey::Identity, hasher); depth]),
            protocol_id: *protocol_id,
            session_id: *session_id,
            cap_width,
        }
    }

    /// Preset: SHA-256 at every level, arity 2, non-hiding. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Two, depth, cap_width)
    }

    /// Preset: SHA-256 at every level, arity 8, non-hiding. Fewest hashes to commit.
    pub fn arity8(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Eight, depth, cap_width)
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Sha256Tree<'_>, TreeError> {
        let prefix = Separator::prefix(&self.protocol_id, &self.session_id)
            .ok_or(TreeError::SeparatorLength)?;
        Tree::direct(
            self.cap_width,
            &self.collection,
            &self.floorplan,
            MinHashes,
            prefix,
        )
    }
}

/// Based: a uniform SHA-256 tree over `SYMBOL`-byte symbols, each hashed by
/// the leaf hasher `L` with the salt the caller passes to `commit_based`
/// (`()` for [`Sha256Leaf`]). It hides nothing by itself; for hiding use
/// [`Sha256HidingConfig`], which samples the salts.
#[derive(Clone, Debug)]
pub struct Sha256BasedConfig<L, const SYMBOL: usize> {
    collection: collection::Collection,
    floorplan: Floorplan<collection::AdapterKey, collection::HasherKey>,
    leaf: L,
    adapter: Rows<SYMBOL>,
    protocol_id: [u8; 32],
    session_id: [u8; 32],
    cap_width: usize,
}

/// The tree a [`Sha256BasedConfig`] configures.
pub type Sha256BasedTree<'a, L, const SYMBOL: usize> =
    Tree<'a, SEPARATOR_LEN, collection::Collection, BasedLeafLayer<'a, Rows<SYMBOL>, L>, MinHashes>;

impl<L, const SYMBOL: usize> Sha256BasedConfig<L, SYMBOL>
where
    L: LeafLayerHasher<SEPARATOR_LEN, InputLayer = Vec<[u8; SYMBOL]>, OutputLayer = Vec<Digest>>,
{
    /// `depth` levels of the given arity above the leaf layer, under a cap of
    /// up to `cap_width` digests: up to `cap_width * arity^depth` symbols.
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
        leaf: L,
    ) -> Self {
        Self {
            collection: collection::Collection::default(),
            floorplan: Floorplan::new(vec![
                (collection::AdapterKey::Identity, hasher_key(arity));
                depth
            ]),
            leaf,
            adapter: Rows,
            protocol_id: *protocol_id,
            session_id: *session_id,
            cap_width,
        }
    }

    /// Preset: SHA-256 at every level, arity 2. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
        leaf: L,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Two, depth, cap_width, leaf)
    }

    /// Preset: SHA-256 at every level, arity 8. Fewest hashes to commit.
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
        )
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Sha256BasedTree<'_, L, SYMBOL>, TreeError> {
        let prefix = Separator::prefix(&self.protocol_id, &self.session_id)
            .ok_or(TreeError::SeparatorLength)?;
        Tree::based(
            &self.adapter,
            self.cap_width,
            &self.collection,
            &self.floorplan,
            &self.leaf,
            MinHashes,
            prefix,
        )
    }
}

/// Salt length of the hiding configurations, in bytes.
pub const HIDING_SALT_LEN: usize = 32;

/// The leaf hasher of [`Sha256HidingConfig`]: `ENCODED = 83 + 32 + SYMBOL`.
pub type Sha256HidingLeaf<const SYMBOL: usize, const ENCODED: usize> =
    Sha256SaltedLeaf<SYMBOL, HIDING_SALT_LEN, ENCODED>;

/// The tree a [`Sha256HidingConfig`] configures.
pub type Sha256HidingTree<'a, const SYMBOL: usize, const ENCODED: usize> =
    Sha256BasedTree<'a, Sha256HidingLeaf<SYMBOL, ENCODED>, SYMBOL>;

/// Hiding: a uniform SHA-256 tree over `SYMBOL`-byte symbols, each hashed
/// with its own 32-byte salt by [`Sha256SaltedLeaf`]; `ENCODED` must equal
/// `83 + 32 + SYMBOL`. Commit with `commit_hiding` (feature `rand`), which
/// samples the salts.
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
///   [`Sha256BasedConfig`].
///
/// The leaf hasher is fixed; an unsalted leaf does not fit:
///
/// ```compile_fail
/// use ark_mc::hashers::sha256_byte_layout::{Sha256HidingConfig, Sha256Leaf};
/// let _ = Sha256HidingConfig::<Sha256Leaf<32, 115>, 32>::arity2(&[1; 32], &[2; 32], 3, 1);
/// ```
#[derive(Clone, Debug)]
pub struct Sha256HidingConfig<const SYMBOL: usize, const ENCODED: usize> {
    based: Sha256BasedConfig<Sha256HidingLeaf<SYMBOL, ENCODED>, SYMBOL>,
}

impl<const SYMBOL: usize, const ENCODED: usize> Sha256HidingConfig<SYMBOL, ENCODED> {
    /// `depth` levels of the given arity above the leaf layer, under a cap of
    /// up to `cap_width` digests: up to `cap_width * arity^depth` symbols.
    pub fn new(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        arity: Arity,
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self {
            based: Sha256BasedConfig::new(
                protocol_id,
                session_id,
                arity,
                depth,
                cap_width,
                Sha256SaltedLeaf,
            ),
        }
    }

    /// Preset: SHA-256 at every level, arity 2, hiding. Smallest openings.
    pub fn arity2(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Two, depth, cap_width)
    }

    /// Preset: SHA-256 at every level, arity 8, hiding. Fewest hashes to commit.
    pub fn arity8(
        protocol_id: &[u8; 32],
        session_id: &[u8; 32],
        depth: usize,
        cap_width: usize,
    ) -> Self {
        Self::new(protocol_id, session_id, Arity::Eight, depth, cap_width)
    }

    /// The configured tree.
    pub fn tree(&self) -> Result<Sha256HidingTree<'_, SYMBOL, ENCODED>, TreeError> {
        self.based.tree()
    }
}

#[cfg(feature = "rand")]
impl<const SYMBOL: usize, const ENCODED: usize> Sha256HidingTree<'_, SYMBOL, ENCODED> {
    /// Commit to `message` with one fresh 32-byte salt per symbol drawn from
    /// `rng`: the output `commit_based` gives under those salts, which the
    /// trapdoor holds. The length and placement are checked before anything
    /// is sampled; a failure of `rng` returns [`TreeError::Randomness`].
    pub fn commit_hiding<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[[u8; SYMBOL]],
        rng: &mut R,
    ) -> Result<crate::CommitOutput<Vec<Digest>, [u8; HIDING_SALT_LEN], collection::Layer>, TreeError>
    {
        self.commit_with_fresh_salts(message, rng)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_hashers::{BatchCompression, Sha256};

    fn separator(message_len: usize, level: u16) -> Separator<'static, SEPARATOR_LEN> {
        Separator::for_layer(
            &Separator::prefix(&[0xa0; 32], &[0xb0; 32]).unwrap(),
            message_len,
            level,
        )
    }

    /// Wire format of an internal vertex, including a padded one.
    #[test]
    fn internal_vertex_layout() {
        let separator = separator(5, 3);
        let children = [[0x11; 32], [0x22; 32], [0x33; 32]];
        let digests = Sha256Node::<2, 147>.hash_layer(&separator, &children);
        assert_eq!(digests.len(), 2);

        let mut full = [0u8; 147];
        full[..32].copy_from_slice(&[0xa0; 32]);
        full[32..64].copy_from_slice(&[0xb0; 32]);
        full[64..72].copy_from_slice(&5u64.to_le_bytes());
        full[72..74].copy_from_slice(&3u16.to_le_bytes());
        full[74..82].copy_from_slice(&0u64.to_le_bytes());
        full[82] = 2;
        full[83..115].copy_from_slice(&[0x11; 32]);
        full[115..147].copy_from_slice(&[0x22; 32]);
        assert_eq!(digests[0], Sha256::<147>.compress(&full));

        let mut padded = [0u8; 147];
        padded[..83].copy_from_slice(&separator.for_node(1, 1));
        padded[83..115].copy_from_slice(&[0x33; 32]);
        assert_eq!(padded[74..82], 1u64.to_le_bytes());
        assert_eq!(padded[82], 1);
        assert_eq!(digests[1], Sha256::<147>.compress(&padded));
    }

    /// Wire format of leaves: `separator ‖ salt ‖ symbol`, child count one.
    #[test]
    fn leaf_layout() {
        let separator = separator(2, 7);
        let symbols = vec![[0x11; 16], [0x22; 16]];
        let salts = [[0x33; 16], [0x44; 16]];
        let digests = Sha256SaltedLeaf::<16, 16, 115>.hash_layer(&separator, &symbols, &salts);
        let mut second = [0u8; 115];
        second[..83].copy_from_slice(&separator.for_node(1, 1));
        second[83..99].copy_from_slice(&[0x44; 16]);
        second[99..].copy_from_slice(&[0x22; 16]);
        assert_eq!(digests[1], Sha256::<115>.compress(&second));

        let mut ranged = [[0u8; 32]; 1];
        crate::LeafRangeHasher::hash_leaves_into(
            &Sha256SaltedLeaf::<16, 16, 115>,
            &separator.starting_at(1),
            &symbols[1..],
            &salts[1..],
            &mut ranged,
        );
        assert_eq!(ranged[0], digests[1]);

        let plain = Sha256Leaf::<16, 99>.hash_layer(&separator, &symbols, &[(), ()]);
        let mut first = [0u8; 99];
        first[..83].copy_from_slice(&separator.for_node(0, 1));
        first[83..].copy_from_slice(&[0x11; 16]);
        assert_eq!(plain[0], Sha256::<99>.compress(&first));
    }

    fn message(len: usize) -> Vec<Digest> {
        (0..len)
            .map(|i| {
                let mut symbol = [0u8; 32];
                symbol[..8].copy_from_slice(&(i as u64).to_le_bytes());
                symbol
            })
            .collect()
    }

    /// Every length up to capacity commits, opens and verifies for each arity
    /// and for a cap wider than one; a wrong length or value is rejected.
    #[test]
    fn roundtrip_every_length() {
        for (arity, depth, cap_width, capacity) in [
            (Arity::Two, 5, 1, 32usize),
            (Arity::Four, 2, 3, 48),
            (Arity::Eight, 2, 1, 64),
        ] {
            let config = Sha256Config::new(&[1; 32], &[2; 32], arity, depth, cap_width);
            let tree = config.tree().unwrap();
            assert_eq!(tree.capacity(), capacity);
            for len in 1..=capacity {
                let message = message(len);
                let committed = tree
                    .commit_direct::<Vec<Digest>>(&message.clone().into())
                    .unwrap();
                assert!(committed.commitment.len() <= cap_width);
                let q = [0, len / 2, len - 1];
                let q: &[usize] = if len == 1 {
                    &q[..1]
                } else if len / 2 == 0 || len / 2 == len - 1 {
                    &[0, len - 1]
                } else {
                    &q
                };
                let opening = tree
                    .open_direct(message.clone(), &committed.trapdoor, q)
                    .unwrap();
                assert!(tree.verify_direct(&committed.commitment, len, q, &opening));
                assert!(!tree.verify_direct(&committed.commitment, len + 1, q, &opening));
                let mut forged = tree
                    .open_direct(message.clone(), &committed.trapdoor, q)
                    .unwrap();
                forged.values[0][31] ^= 1;
                assert!(!tree.verify_direct(&committed.commitment, len, q, &forged));
            }
            assert_eq!(
                tree.commit_direct::<Vec<Digest>>(&message(capacity + 1).into())
                    .err(),
                Some(TreeError::InvalidPlacement)
            );
        }
    }

    /// The optimal placement spends `n - 1` hashes on a binary tree of 513
    /// leaves where the padded tree spends 521.
    #[test]
    fn optimal_placement_is_used() {
        let config = Sha256Config::new(&[1; 32], &[2; 32], Arity::Two, 10, 1);
        let tree = config.tree().unwrap();
        let committed = tree
            .commit_direct::<Vec<Digest>>(&message(513).into())
            .unwrap();
        let hashes: usize = committed.trapdoor.layers.iter().map(|l| l.len()).sum();
        assert_eq!(hashes, 512);
    }

    /// Structurally malformed openings are rejected, never panicked on:
    /// missing or surplus coset rows and items, wrong value or index counts,
    /// absurd lengths.
    #[test]
    fn malformed_openings_are_rejected() {
        let config = Sha256Config::new(&[1; 32], &[2; 32], Arity::Four, 3, 2);
        let tree = config.tree().unwrap();
        let len = 77;
        let message = message(len);
        let committed = tree
            .commit_direct::<Vec<Digest>>(&message.clone().into())
            .unwrap();
        let cap = &committed.commitment;
        let q = [4usize, 5, 40, 76];
        let open = || {
            tree.open_direct(message.clone(), &committed.trapdoor, &q)
                .unwrap()
        };
        assert!(tree.verify_direct(cap, len, &q, &open()));

        for row in 0..3 {
            let mut o = open();
            o.coset.remove(row);
            assert!(!tree.verify_direct(cap, len, &q, &o));

            let mut o = open();
            o.coset.insert(row, collection::Layer::Digests(Vec::new()));
            assert!(!tree.verify_direct(cap, len, &q, &o));

            let mut o = open();
            let collection::Layer::Digests(items) = &mut o.coset[row];
            items.push([9; 32]);
            assert!(!tree.verify_direct(cap, len, &q, &o));

            let mut o = open();
            let collection::Layer::Digests(items) = &mut o.coset[row];
            if items.pop().is_some() {
                assert!(!tree.verify_direct(cap, len, &q, &o));
            }
        }
        let mut o = open();
        o.values.pop();
        assert!(!tree.verify_direct(cap, len, &q, &o));
        let mut o = open();
        o.values.push([0; 32]);
        assert!(!tree.verify_direct(cap, len, &q, &o));
        let mut o = open();
        o.salts.pop();
        assert!(!tree.verify_direct(cap, len, &q, &o));

        let o = open();
        for bad_q in [
            &[][..],
            &[4, 5, 40],
            &[4, 5, 40, 77],
            &[5, 4, 40, 76],
            &[4, 4, 40, 76],
        ] {
            assert!(!tree.verify_direct(cap, len, bad_q, &o));
        }
        for bad_len in [0, 1, 76, 78, 129, usize::MAX] {
            assert!(!tree.verify_direct(cap, bad_len, &q, &o));
        }
        let mut short_cap = cap.clone();
        short_cap.pop();
        assert!(!tree.verify_direct(&short_cap, len, &q, &o));
        let mut long_cap = cap.clone();
        long_cap.push([0; 32]);
        assert!(!tree.verify_direct(&long_cap, len, &q, &o));
    }

    #[test]
    fn errors_are_returned_not_panicked() {
        let config = Sha256Config::new(&[1; 32], &[2; 32], Arity::Two, 3, 1);
        let tree = config.tree().unwrap();
        let message = message(5);
        let committed = tree
            .commit_direct::<Vec<Digest>>(&message.clone().into())
            .unwrap();
        assert_eq!(
            tree.commit_direct::<Vec<Digest>>(&Vec::<Digest>::new().into())
                .err(),
            Some(TreeError::InvalidPlacement)
        );
        for bad in [&[][..], &[5], &[2, 1], &[1, 1]] {
            assert_eq!(
                tree.open_direct(message.clone(), &committed.trapdoor, bad)
                    .err(),
                Some(TreeError::InvalidQuery)
            );
        }
        // A trapdoor for a different length is refused.
        let other = tree
            .commit_direct::<Vec<Digest>>(&super::tests::message(6).into())
            .unwrap();
        assert_eq!(
            tree.open_direct(message.clone(), &other.trapdoor, &[0])
                .err(),
            Some(TreeError::Trapdoor)
        );
        assert_eq!(
            Sha256Config::new(&[1; 32], &[2; 32], Arity::Two, 0, 1)
                .tree()
                .err(),
            Some(TreeError::EmptyFloorplan)
        );
    }

    /// The hiding presets commit, open and verify, and the salt is bound.
    #[test]
    fn hiding_presets_round_trip() {
        let leaf = Sha256SaltedLeaf::<48, 32, { 83 + 32 + 48 }>;
        let symbols: Vec<[u8; 48]> = (0..100usize).map(|i| [i as u8; 48]).collect();
        let salts: Vec<[u8; 32]> = (0..100usize).map(|i| [!(i as u8); 32]).collect();
        for config in [
            Sha256BasedConfig::arity2(&[1; 32], &[2; 32], 7, 1, leaf),
            Sha256BasedConfig::arity8(&[1; 32], &[2; 32], 3, 1, leaf),
        ] {
            let tree = config.tree().unwrap();
            let committed = tree
                .commit_based::<_, Vec<Digest>>(&symbols, &salts)
                .unwrap();
            let queried = [symbols[0], symbols[57], symbols[99]];
            let opening = tree
                .open_based(&queried, &committed.trapdoor, &[0, 57, 99])
                .unwrap();
            assert!(tree.verify_based(&committed.commitment, 100, &[0, 57, 99], &opening));
            // The copy-free entry commits to the same thing.
            let in_place = tree
                .commit_symbols::<Vec<Digest>>(&symbols, &salts)
                .unwrap();
            assert_eq!(in_place.commitment, committed.commitment);

            let mut other = salts.clone();
            other[57][0] ^= 1;
            let changed = tree
                .commit_based::<_, Vec<Digest>>(&symbols, &other)
                .unwrap();
            assert_ne!(changed.commitment, committed.commitment);
        }
    }

    #[test]
    fn unsalted_leaves_commit_in_place() {
        let leaf = Sha256Leaf::<48, { 83 + 48 }>;
        let symbols: Vec<[u8; 48]> = (0..100usize).map(|i| [i as u8; 48]).collect();
        let salts = vec![(); 100];
        let tree_config = Sha256BasedConfig::arity2(&[1; 32], &[2; 32], 7, 1, leaf);
        let tree = tree_config.tree().unwrap();
        let copied = tree
            .commit_based::<_, Vec<Digest>>(&symbols, &salts)
            .unwrap();
        let in_place = tree
            .commit_symbols::<Vec<Digest>>(&symbols, &salts)
            .unwrap();
        assert_eq!(in_place.commitment, copied.commitment);
        let queried = [symbols[3], symbols[98]];
        let opening = tree
            .open_based(&queried, &in_place.trapdoor, &[3, 98])
            .unwrap();
        assert!(tree.verify_based(&in_place.commitment, 100, &[3, 98], &opening));
    }
}
