//! Authentication paths selected using native slices and vectors.
#![allow(clippy::expect_used, reason = "deferred: see docs/PANIC_INVENTORY.md")]
use crate::core::layer_backend::LayerBackend;
use crate::tree::verify::is_valid_query;
use crate::{LayerAdapter, LeafLayerHasher, PlacementOracle, Trapdoor};
use alloc::vec::Vec;

/// Queried values, salts and the authentication coset for each internal level.
#[derive(Clone, Debug)]
pub struct Opening<Values, Salt, OutputLayer> {
    pub values: Values,
    pub salts: Vec<Salt>,
    pub coset: Vec<OutputLayer>,
}

/// Select siblings and track their parents.
///
/// A level's arrivals are `input` followed by `tail`: the digest layer the
/// level below stored in the trapdoor, then the items it promoted (empty when
/// it promoted none). Reading through the two slices means a promoting level
/// costs a copy of its promoted items only, not of the stored layer.
/// `vertices` is the length of this level's stored digest layer. When the
/// level promotes, the returned tail holds its last `width % arity` arrivals.
#[doc(hidden)]
pub fn select_siblings<T: Clone>(
    input: &[T],
    tail: &[T],
    vertices: usize,
    tracked: &[usize],
    arity: usize,
    carry: bool,
) -> (Vec<T>, Option<Vec<T>>, Vec<usize>) {
    let split = input.len();
    let width = split + tail.len();
    assert!(is_valid_query(tracked, width));
    let remainder = width % arity;
    let expected = width / arity + usize::from(remainder > 0 && !carry);
    // `assert!` rather than `assert_eq!`: the Lean extraction has no model of
    // the formatted panic message.
    assert!(vertices == expected, "trapdoor/placement mismatch");
    let mut siblings = Vec::new();
    let mut indices = Vec::with_capacity(tracked.len());
    let mut t = 0;
    while t < tracked.len() {
        let index = tracked[t];
        if carry && index >= width - remainder {
            indices.push(vertices + (index - (width - remainder)));
            t += 1;
        } else {
            let start = (index / arity) * arity;
            let end = start + core::cmp::min(arity, width - start);
            let mut path = t;
            for node in start..end {
                if path < tracked.len() && tracked[path] == node {
                    path += 1;
                } else {
                    siblings.push(node);
                }
            }
            indices.push(index / arity);
            t = path;
        }
    }
    // A loop rather than an iterator chain, which Aeneas does not translate.
    let mut selected = Vec::with_capacity(siblings.len());
    let mut s = 0;
    while s < siblings.len() {
        let i = siblings[s];
        if i < split {
            selected.push(input[i].clone());
        } else {
            selected.push(tail[i - split].clone());
        }
        s += 1;
    }
    let carried = if carry && remainder > 0 {
        let mut next = Vec::with_capacity(remainder);
        let mut i = width - remainder;
        while i < width {
            if i < split {
                next.push(input[i].clone());
            } else {
                next.push(tail[i - split].clone());
            }
            i += 1;
        }
        Some(next)
    } else {
        None
    };
    (selected, carried, indices)
}

use crate::tree::{Tree, TreeError};
use crate::{BasedLeafLayer, DirectLeafLayer};

impl<'a, const N: usize, B: LayerBackend<N>, Leaf, P: PlacementOracle> Tree<'a, N, B, Leaf, P> {
    /// The internal trapdoor layers must have exactly the widths of the shape.
    fn check_trapdoor(
        &self,
        layers: &[B::Layer],
        flags: &[bool],
        message_len: usize,
    ) -> Result<(), TreeError> {
        let shape = self.shape(flags, message_len);
        check_layer_lengths(self.layer_backend, layers, &shape)
    }

    /// Walk the levels bottom-up, collecting the coset of the queried indices.
    fn coset(
        &self,
        message: &B::Layer,
        layers: &[B::Layer],
        flags: &[bool],
        q: &[usize],
    ) -> Vec<B::Layer> {
        collect_coset(self.layer_backend, &self.arities, message, layers, flags, q)
    }
}

impl<'a, const N: usize, B: LayerBackend<N>, T: Clone, P: PlacementOracle>
    Tree<'a, N, B, DirectLeafLayer<Vec<T>>, P>
where
    Vec<T>: Into<B::Layer>,
{
    /// Open a direct tree, copying just the queried values and their proof nodes.
    pub fn open_direct(
        &self,
        message: Vec<T>,
        trapdoor: &Trapdoor<(), B::Layer>,
        q: &[usize],
    ) -> Result<Opening<Vec<T>, (), B::Layer>, TreeError> {
        if !is_valid_query(q, message.len()) {
            return Err(TreeError::InvalidQuery);
        }
        let values = queried_values(&message, q);
        let message: B::Layer = message.into();
        self.open_direct_at(&message, values, trapdoor, q)
    }

    /// As [`Self::open_direct`], borrowing the message layer instead of
    /// consuming it. `values` are the message symbols at the queried indices,
    /// in order; the caller supplies them.
    pub fn open_direct_at(
        &self,
        message: &B::Layer,
        values: Vec<T>,
        trapdoor: &Trapdoor<(), B::Layer>,
        q: &[usize],
    ) -> Result<Opening<Vec<T>, (), B::Layer>, TreeError> {
        let message_len = self.layer_backend.layer_len(message);
        let flags = self
            .placement_for(message_len)
            .ok_or(TreeError::InvalidPlacement)?;
        if !is_valid_query(q, message_len) {
            return Err(TreeError::InvalidQuery);
        }
        if values.len() != q.len() {
            return Err(TreeError::LengthMismatch);
        }
        self.check_trapdoor(&trapdoor.layers, &flags, message_len)?;
        let coset = self.coset(message, &trapdoor.layers, &flags, q);
        Ok(Opening {
            values,
            salts: alloc::vec![(); q.len()],
            coset,
        })
    }
}

impl<'a, const N: usize, B: LayerBackend<N>, A, H, P: PlacementOracle>
    Tree<'a, N, B, BasedLeafLayer<'a, A, H>, P>
where
    A: LayerAdapter,
    H: LeafLayerHasher<N>,
    H::OutputLayer: Default + Into<B::Layer>,
{
    /// Open a based tree; its trapdoor stores the leaf digests before the internal layers.
    /// `values` are the message symbols at the queried indices, in order.
    #[allow(clippy::type_complexity)]
    pub fn open_based<M: Clone>(
        &self,
        values: &[M],
        trapdoor: &Trapdoor<H::Salt, B::Layer>,
        q: &[usize],
    ) -> Result<Opening<Vec<M>, H::Salt, B::Layer>, TreeError>
    where
        A: LayerAdapter<Input = [M]>,
        H::Salt: Clone,
    {
        let Some((leaves, layers)) = trapdoor.layers.split_first() else {
            return Err(TreeError::Trapdoor);
        };
        let message_len = self.layer_backend.layer_len(leaves);
        let flags = self
            .placement_for(message_len)
            .ok_or(TreeError::InvalidPlacement)?;
        if !is_valid_query(q, message_len) {
            return Err(TreeError::InvalidQuery);
        }
        if values.len() != q.len() || trapdoor.salts.len() != message_len {
            return Err(TreeError::LengthMismatch);
        }
        self.check_trapdoor(layers, &flags, message_len)?;
        let coset = self.coset(leaves, layers, &flags, q);
        Ok(Opening {
            values: values.to_vec(),
            salts: q.iter().map(|&i| trapdoor.salts[i].clone()).collect(),
            coset,
        })
    }
}

fn queried_values<T: Clone>(message: &[T], q: &[usize]) -> Vec<T> {
    let mut values = Vec::with_capacity(q.len());
    let mut j = 0;
    while j < q.len() {
        values.push(message[q[j]].clone());
        j += 1;
    }
    values
}

fn check_layer_lengths<const N: usize, B: LayerBackend<N>>(
    backend: &B,
    layers: &[B::Layer],
    shape: &[(usize, usize)],
) -> Result<(), TreeError> {
    let d = shape.len();
    if layers.len() != d {
        return Err(TreeError::Trapdoor);
    }
    let mut j = 0;
    while j < d && backend.layer_len(&layers[d - 1 - j]) == shape[j].1 {
        j += 1;
    }
    if j == d {
        Ok(())
    } else {
        Err(TreeError::Trapdoor)
    }
}

fn collect_coset<const N: usize, B: LayerBackend<N>>(
    backend: &B,
    arities: &[usize],
    message: &B::Layer,
    layers: &[B::Layer],
    flags: &[bool],
    q: &[usize],
) -> Vec<B::Layer> {
    let d = arities.len();
    let mut coset = Vec::with_capacity(d);
    let mut carried = None;
    let mut tracked = q.to_vec();
    // The arrivals of a level are the layer the level below stored (or the
    // message) followed by the items it promoted, `carried`.
    let stored: Option<B::Layer> = None;
    let mut j = d;
    while j > 0 {
        j -= 1;
        let input = super::tree::arrivals_at(&stored, &layers[..d - 1 - j], message);
        let (siblings, next, indices) = backend.select_siblings(
            input,
            &carried,
            &layers[d - 1 - j],
            &tracked,
            arities[j],
            flags[j],
        );
        coset.push(siblings);
        carried = next;
        tracked = indices;
    }
    coset
}

#[cfg(test)]
mod tests {
    use crate::core::floorplan::tests::{collections, test_floorplan, Layer, SID};
    use crate::tree::output::CommitOutput;
    use crate::tree::tree::tests::{
        based_test_tree, deep_mixed_floorplan, mixed_floorplan, msg, test_tree,
    };
    use alloc::vec::Vec;

    // Configs where the width fold ends at exactly one root-hashed item — the
    // proper commitments (an independent oracle for `is_valid_placement`).
    fn proper(n: usize, arities: &[usize], carry: &[bool], cap: usize) -> bool {
        // a valid placement never carries at the root
        if carry[0] {
            return false;
        }
        let mut w = n;
        for j in (0..arities.len()).rev() {
            let a = arities[j];
            let f = w / a;
            let r = w % a;
            let vertices = if r > 0 && !carry[j] { f + 1 } else { f };
            w = vertices + if carry[j] { r } else { 0 };
        }
        w <= cap
    }

    // A counter in the low bytes: every leaf distinct for any n, and never
    // equal to `poison`'s all-0xEE symbol.
    fn distinct_msg(n: usize) -> Vec<[u8; 32]> {
        (0..n)
            .map(|i| {
                let mut symbol = [0u8; 32];
                symbol[..8].copy_from_slice(&(i as u64).to_le_bytes());
                symbol
            })
            .collect()
    }

    // Overwrite the first node with a value the message never contained.
    fn poison(layer: &mut Layer) {
        match layer {
            Layer::Bytes32(v) => v[0] = [0xEE; 32],
            _ => panic!("test fixture uses byte layers"),
        }
    }

    fn pop_item(layer: &mut Layer) {
        match layer {
            Layer::Bytes32(v) => {
                v.pop();
            }
            _ => panic!("test fixture uses byte layers"),
        }
    }

    fn push_poison(layer: &mut Layer) {
        match layer {
            Layer::Bytes32(v) => v.push([0xEE; 32]),
            _ => panic!("test fixture uses byte layers"),
        }
    }

    // All non-empty queries for small n; singletons, adjacent pairs, the
    // spanning pair, and the full set for larger n.
    fn queries(n: usize) -> Vec<Vec<usize>> {
        if n <= 6 {
            (1usize..1 << n)
                .map(|mask| (0..n).filter(|i| mask >> i & 1 == 1).collect())
                .collect()
        } else {
            let mut qs: Vec<Vec<usize>> = (0..n).map(|i| alloc::vec![i]).collect();
            qs.extend((0..n - 1).map(|i| alloc::vec![i, i + 1]));
            qs.push(alloc::vec![0, n - 1]);
            qs.push((0..n).collect());
            qs
        }
    }

    #[test]
    fn opens_and_verifies_exhaustively() {
        // Two plans over the same collections: mixed 2-level (capacity 6) and mixed
        // 3-level (capacity 18, carries can skip a level). For every proper
        // (n, carry, Q): open then verify; then tamper every component.
        let collections = collections();
        for floorplan in [mixed_floorplan(), deep_mixed_floorplan()] {
            let d = floorplan.depth();
            let arities: Vec<usize> = (0..d).map(|j| floorplan.arity(&collections, j)).collect();
            let capacity: usize = arities.iter().product();

            for (cap, n) in [1usize, 2, 3]
                .into_iter()
                .flat_map(|cap| (1..=capacity * cap).map(move |n| (cap, n)))
            {
                let msg = msg(n, 1);
                for c in 0..(1usize << d) {
                    let carry: Vec<bool> = (0..d).map(|j| c >> j & 1 == 1).collect();
                    if !proper(n, &arities, &carry, cap) {
                        continue;
                    }
                    let tree = test_tree(&floorplan, &collections, carry.as_slice(), cap, &SID);
                    let CommitOutput {
                        commitment: root,
                        trapdoor: td,
                    } = tree
                        .commit_direct::<Vec<[u8; 32]>>(&(msg.clone()).into())
                        .unwrap();

                    for q in queries(n) {
                        let opening = tree.open_direct(msg.clone(), &td, &q).unwrap();
                        assert!(
                            tree.verify_direct(&root, n, &q, &opening),
                            "n={n} carry={carry:?} q={q:?} d={d}"
                        );

                        // Opening the whole message leaves nothing to transmit.
                        if q.len() == n {
                            assert!(opening.coset.iter().all(|layer| layer.is_empty()));
                        }

                        // Tampered value: a symbol the message never contained.
                        let mut bad = tree.open_direct(msg.clone(), &td, &q).unwrap();
                        bad.values[0][0] ^= 0xff;
                        assert!(!tree.verify_direct(&root, n, &q, &bad));

                        // A singleton claiming another leaf's index.
                        if q.len() == 1 && n > 1 {
                            let claimed = alloc::vec![(q[0] + 1) % n];
                            assert!(!tree.verify_direct(&root, n, &claimed, &opening));
                        }

                        // Tampered coset item, if the opening transmits any.
                        let mut bad = tree.open_direct(msg.clone(), &td, &q).unwrap();
                        if let Some(level) = bad.coset.iter_mut().find(|level| !level.is_empty()) {
                            poison(level);
                            assert!(!tree.verify_direct(&root, n, &q, &bad));
                        }

                        // Malformed A: a missing node, an extra node, a trailing layer.
                        let mut bad = tree.open_direct(msg.clone(), &td, &q).unwrap();
                        if let Some(level) = bad.coset.iter_mut().find(|level| !level.is_empty()) {
                            pop_item(level);
                            assert!(!tree.verify_direct(&root, n, &q, &bad));
                        }
                        let mut bad = tree.open_direct(msg.clone(), &td, &q).unwrap();
                        push_poison(&mut bad.coset[0]);
                        assert!(!tree.verify_direct(&root, n, &q, &bad));
                        let mut bad = tree.open_direct(msg.clone(), &td, &q).unwrap();
                        bad.coset.push(Layer::Bytes32(Vec::new()));
                        assert!(!tree.verify_direct(&root, n, &q, &bad));

                        // A different tree (other session id) must reject.
                        let other_session =
                            test_tree(&floorplan, &collections, carry.as_slice(), cap, &[0; 32]);
                        assert!(!other_session.verify_direct(&root, n, &q, &opening));
                    }
                }
            }
        }
    }

    // The realistic shape: 22 arity-2 levels, capacity 2^22. The message is a
    // few thousand leaves — a floorplan is sized once for the largest message
    // it will ever carry, and every shorter message folds to width 1 well
    // below the root, so the upper levels hash single-child vertices.
    #[test]
    fn opens_and_verifies_at_realistic_capacity() {
        let floorplan = test_floorplan();
        let collections = collections();
        assert_eq!(floorplan.capacity(&collections), 1 << 22);

        let n = 5_000;
        let message = distinct_msg(n);
        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);
        let CommitOutput {
            commitment: root,
            trapdoor: td,
        } = tree
            .commit_direct::<Vec<[u8; 32]>>(&(message.clone()).into())
            .unwrap();

        assert_eq!(td.layers.len(), 22);
        assert_eq!(root.len(), 1);
        // The stored widths are the halving fold of n, bottom-up; once it
        // reaches 1 the remaining levels hash a single child apiece.
        let widths: Vec<usize> = td.layers.iter().map(|layer| layer.len()).collect();
        let expected: Vec<usize> = {
            let mut w = n;
            (0..22)
                .map(|_| {
                    w = w / 2 + usize::from(w % 2 != 0);
                    w
                })
                .collect()
        };
        assert_eq!(widths, expected);

        let other_session = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &[0; 32]);
        for q in [
            &[0usize][..],
            &[n - 1][..],
            &[n / 2][..],
            &[0, 1][..],
            &[0, n / 2, n - 1][..],
            &[7, 8, 9, 10][..],
        ] {
            let opening = tree.open_direct(message.clone(), &td, q).unwrap();
            assert_eq!(opening.coset.len(), 22);
            assert!(tree.verify_direct(&root, n, q, &opening), "q={q:?}");

            // A tampered value must not verify against the same root.
            let mut bad = tree.open_direct(message.clone(), &td, q).unwrap();
            bad.values[0][0] ^= 0xff;
            assert!(!tree.verify_direct(&root, n, q, &bad));

            // Neither may an honest opening under a different session.
            assert!(!other_session.verify_direct(&root, n, q, &opening));
        }
    }

    #[test]
    fn opens_and_verifies_based_leaf_layer_exhaustively() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let arities = [2usize, 3];

        for (cap, n) in [1usize, 2, 3]
            .into_iter()
            .flat_map(|cap| (1..=6 * cap).map(move |n| (cap, n)))
        {
            let msg: Vec<[u8; 16]> = (0..n).map(|i| [i as u8 + 1; 16]).collect();
            let salts: Vec<[u8; 16]> = (0..n).map(|i| [i as u8 + 50; 16]).collect();
            for c in 0..4usize {
                let carry: Vec<bool> = (0..2).map(|j| c >> j & 1 == 1).collect();
                if !proper(n, &arities, &carry, cap) {
                    continue;
                }
                let tree = based_test_tree(&floorplan, &collections, carry.as_slice(), cap, &SID);
                let CommitOutput {
                    commitment: root,
                    trapdoor: td,
                } = tree.commit_based::<_, Vec<[u8; 32]>>(&msg, &salts).unwrap();

                for q in queries(n) {
                    let values: Vec<[u8; 16]> = q.iter().map(|&i| msg[i]).collect();
                    let opening = tree.open_based(&values, &td, &q).unwrap();
                    assert!(
                        tree.verify_based(&root, n, &q, &opening),
                        "n={n} carry={carry:?} q={q:?}"
                    );

                    if q.len() == n {
                        assert!(opening.coset.iter().all(|layer| layer.is_empty()));
                    }

                    // A wrong salt or wrong value must both break the leaf hash.
                    let mut bad = tree.open_based(&values, &td, &q).unwrap();
                    bad.salts[0] = [0xEE; 16];
                    assert!(!tree.verify_based(&root, n, &q, &bad));
                    let mut bad = tree.open_based(&values, &td, &q).unwrap();
                    bad.values[0] = [0xEE; 16];
                    assert!(!tree.verify_based(&root, n, &q, &bad));
                }
            }
        }
    }
}
