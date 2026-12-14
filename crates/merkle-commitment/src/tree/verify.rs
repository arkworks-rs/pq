//! Proof reconstruction and cap comparison over native slices and vectors.
use crate::core::layer_backend::{CapVerifier, LayerBackend};
use crate::{LayerAdapter, LeafLayerHasher, Opening, PlacementOracle, Separator};
use alloc::vec::Vec;

/// Reconstruct queried parents using native vectors and slices. The hash call
/// is specialized to this input/output alphabet pair; no nodes are type-erased.
///
/// `hash` is called at most once, with the children of every reconstructed
/// parent laid end to end and the parents' indices; it returns one digest per
/// parent. Only the last parent can have fewer than `arity` children.
#[doc(hidden)]
#[allow(clippy::too_many_arguments)]
pub fn reconstruct_parents<T: Clone, U: Clone>(
    items: &[T],
    proof: &[T],
    carried_items: Option<&[U]>,
    indices: &[usize],
    width: usize,
    arity: usize,
    carry: bool,
    hash: impl FnOnce(&[T], &[usize]) -> Option<Vec<U>>,
) -> Option<(Vec<U>, Vec<usize>, usize)> {
    if arity == 0 || items.len() != indices.len() || !is_valid_query(indices, width) {
        return None;
    }
    let remainder = width % arity;
    let vertices = width / arity + usize::from(remainder > 0 && !carry);
    let mut next_indices = Vec::with_capacity(indices.len());
    let mut carried_out: Vec<U> = Vec::new();
    let mut windows = Vec::new();
    let mut parents = Vec::new();
    let mut ci = 0;
    let mut ti = 0;
    let mut t = 0;
    // Missing proof data clears `valid` and ends both loops; nothing is
    // hashed and `None` is returned. (Aeneas does not translate an early
    // return from inside a loop.)
    let mut valid = true;
    while t < indices.len() && valid {
        let index = indices[t];
        if carry && index >= width - remainder {
            let value = match carried_items {
                Some(carried_items) => carried_items.get(ti),
                None => None,
            };
            match value {
                Some(value) => carried_out.push(value.clone()),
                None => valid = false,
            }
            ti += 1;
            next_indices.push(vertices + (index - (width - remainder)));
            t += 1;
        } else {
            let parent = index / arity;
            let start = parent * arity;
            let count = core::cmp::min(arity, width - start);
            let mut end = t;
            while end < indices.len() && indices[end] < start + count {
                end += 1;
            }
            let mut path = t;
            let mut node = 0;
            while node < count && valid {
                if path < end && indices[path] == start + node {
                    path += 1;
                    if ti < items.len() {
                        windows.push(items[ti].clone());
                    } else {
                        valid = false;
                    }
                    ti += 1;
                } else {
                    if ci < proof.len() {
                        windows.push(proof[ci].clone());
                    } else {
                        valid = false;
                    }
                    ci += 1;
                }
                node += 1;
            }
            parents.push(parent);
            next_indices.push(parent);
            t = end;
        }
    }
    if !valid || ci != proof.len() || ti != items.len() {
        return None;
    }
    // Indices increase, so every hashed parent precedes every carried item.
    let mut next_items = if parents.is_empty() {
        Vec::new()
    } else {
        let digests = hash(&windows, &parents)?;
        if digests.len() != parents.len() {
            return None;
        }
        digests
    };
    next_items.append(&mut carried_out);
    Some((
        next_items,
        next_indices,
        vertices + if carry { remainder } else { 0 },
    ))
}

// Q sorted, without duplicates, non-empty, within [n].
pub fn is_valid_query(q: &[usize], message_len: usize) -> bool {
    if q.is_empty() {
        return false;
    }
    let mut valid = q[0] < message_len;
    let mut i = 1;
    while i < q.len() && valid {
        valid = q[i - 1] < q[i] && q[i] < message_len;
        i += 1;
    }
    valid
}

/// Compare reconstructed queried roots directly with the borrowed commitment.
#[doc(hidden)]
pub fn verify_cap<T: PartialEq>(
    cap: &[T],
    computed: &[T],
    indices: &[usize],
    width: usize,
) -> bool {
    cap.len() == width
        && computed.len() == indices.len()
        && !indices.is_empty()
        && indices
            .iter()
            .zip(computed)
            .all(|(&i, value)| cap.get(i) == Some(value))
}

use crate::tree::Tree;
use crate::{BasedLeafLayer, DirectLeafLayer};

impl<'a, const N: usize, B: LayerBackend<N>, T: Clone, P: PlacementOracle>
    Tree<'a, N, B, DirectLeafLayer<Vec<T>>, P>
where
    Vec<T>: Into<B::Layer>,
{
    /// Reconstruct successive levels from a direct opening and compare the cap.
    /// Malformed proofs are rejected at the typed dispatch boundary or inside
    /// `reconstruct_parents`; nothing here panics on prover-supplied data.
    pub fn verify_direct<Cap: ?Sized>(
        &self,
        cap: &Cap,
        len: usize,
        q: &[usize],
        opening: &Opening<Vec<T>, (), B::Layer>,
    ) -> bool
    where
        B: CapVerifier<Cap, B::Layer>,
    {
        let d = self.floorplan.depth();
        // The value count is checked here, before the values are cloned.
        if !is_valid_query(q, len)
            || opening.values.len() != q.len()
            || opening.salts.len() != q.len()
            || opening.coset.len() != d
        {
            return false;
        }
        let Some(flags) = self.placement_for(len) else {
            return false;
        };
        verify_levels(
            self.layer_backend,
            self.floorplan.levels(),
            &self.separator_prefix,
            &flags,
            cap,
            len,
            q,
            opening.values.clone().into(),
            &opening.coset,
        )
    }
}

impl<'a, const N: usize, B: LayerBackend<N>, A, H, P: PlacementOracle>
    Tree<'a, N, B, BasedLeafLayer<'a, A, H>, P>
where
    A: LayerAdapter,
    H: LeafLayerHasher<N>,
    H::OutputLayer: Default + Into<B::Layer>,
{
    /// Recreate the queried leaves under their global separator indices, then
    /// reconstruct successive levels and compare the cap.
    pub fn verify_based<M, Cap: ?Sized>(
        &self,
        cap: &Cap,
        len: usize,
        q: &[usize],
        opening: &Opening<Vec<M>, H::Salt, B::Layer>,
    ) -> bool
    where
        A: LayerAdapter<Input = [M], Output = H::InputLayer>,
        B: CapVerifier<Cap, B::Layer>,
    {
        let d = self.floorplan.depth();
        if !is_valid_query(q, len)
            || opening.values.len() != q.len()
            || opening.salts.len() != q.len()
            || opening.coset.len() != d
        {
            return false;
        }
        let Some(flags) = self.placement_for(len) else {
            return false;
        };
        let inputs = self.leaf_layer.adapter().adapt_layer(&opening.values);
        if !self.leaf_layer.hasher().accepts(&inputs) {
            return false;
        }
        let leaf_separator = Separator::for_layer(&self.separator_prefix, len, d as u16);
        let leaves = self.leaf_layer.hasher().hash_layer(
            &leaf_separator.for_queried(q),
            &inputs,
            &opening.salts,
        );
        let mut items: B::Layer = leaves.into();
        let mut width = len;
        let mut indices = q.to_vec();
        for j in (0..d).rev() {
            let (adapter, hasher) = self.floorplan.levels()[j];
            let separator = Separator::for_layer(&self.separator_prefix, len, j as u16);
            let Some((next, next_indices, next_width)) = self.layer_backend.reconstruct_parents(
                adapter,
                hasher,
                &items,
                &opening.coset[d - 1 - j],
                &indices,
                width,
                flags[j],
                &separator,
            ) else {
                return false;
            };
            items = next;
            indices = next_indices;
            width = next_width;
        }
        self.layer_backend.verify_cap(cap, &items, &indices, width)
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "a plain function rather than a struct of arguments, the form the Lean extraction models"
)]
fn verify_levels<const N: usize, B: LayerBackend<N> + CapVerifier<Cap, B::Layer>, Cap: ?Sized>(
    backend: &B,
    levels: &[(B::AdapterKey, B::HasherKey)],
    prefix: &[u8; N],
    flags: &[bool],
    cap: &Cap,
    len: usize,
    q: &[usize],
    initial: B::Layer,
    coset: &[B::Layer],
) -> bool {
    let d = levels.len();
    let mut items: B::Layer = initial;
    let mut width = len;
    let mut indices = q.to_vec();
    let mut j = d;
    while j > 0 {
        j -= 1;
        let (adapter, hasher) = levels[j];
        let separator = Separator::for_layer(prefix, len, j as u16);
        let Some((next, next_indices, next_width)) = backend.reconstruct_parents(
            adapter,
            hasher,
            &items,
            &coset[d - 1 - j],
            &indices,
            width,
            flags[j],
            &separator,
        ) else {
            return false;
        };
        items = next;
        indices = next_indices;
        width = next_width;
    }
    backend.verify_cap(cap, &items, &indices, width)
}

#[cfg(test)]
mod tests {
    use crate::core::floorplan::tests::{collections, Layer, SID};
    use crate::tree::output::CommitOutput;
    use crate::tree::tree::tests::{mixed_floorplan, msg, test_tree};
    use crate::Opening;
    use alloc::vec::Vec;

    #[test]
    fn enormous_claimed_width_with_a_carried_query_does_not_overflow() {
        // Exercise carry-index arithmetic directly; public verification also
        // requires the full placement to fit the cap.
        let (items, indices, width) = super::reconstruct_parents(
            &[[7u8; 32]],
            &[],
            Some(&[[7u8; 32]][..]),
            &[usize::MAX - 1],
            usize::MAX,
            2,
            true,
            |_, _| panic!("carried nodes are not hashed"),
        )
        .unwrap();
        assert_eq!(items, alloc::vec![[7; 32]]);
        assert_eq!(indices, [usize::MAX / 2]);
        assert_eq!(width, usize::MAX / 2 + 1);
    }

    #[test]
    fn rejects_malformed_queries() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);
        let msg = msg(5, 1);
        let CommitOutput {
            commitment: root,
            trapdoor: td,
        } = tree
            .commit_direct::<Vec<[u8; 32]>>(&(msg.clone()).into())
            .unwrap();
        let opening = tree.open_direct(msg.clone(), &td, &[0, 1]).unwrap();

        // Empty, unsorted, duplicated, out-of-range, and wrong-size queries.
        for q in [&[][..], &[1, 0][..], &[0, 0][..], &[0, 5][..], &[0][..]] {
            assert!(!tree.verify_direct(&root, 5, q, &opening));
        }
    }

    #[test]
    fn forged_value_is_rejected() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);
        let msg = msg(1, 1);
        let CommitOutput {
            commitment: root, ..
        } = tree.commit_direct::<Vec<[u8; 32]>>(&(msg).into()).unwrap();

        // The value has the correct type but was never committed.
        let bad = Opening::<Vec<[u8; 32]>, (), Layer> {
            values: alloc::vec![[0u8; 32]],
            salts: alloc::vec![()],
            coset: alloc::vec![Layer::Bytes32(Vec::new()), Layer::Bytes32(Vec::new()),],
        };
        // Typed values still need their commitment checked.
        let ok = tree.verify_direct(&root, 1, &[0], &bad);
        assert!(!ok, "should reject, got {ok}");
    }

    #[test]
    fn wrong_coset_alphabet_is_rejected() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);
        let message = msg(5, 1);
        let CommitOutput {
            commitment,
            trapdoor,
        } = tree
            .commit_direct::<Vec<[u8; 32]>>(&(message.clone()).into())
            .unwrap();
        for query in [alloc::vec![0], alloc::vec![2]] {
            let mut opening = tree
                .open_direct(message.clone(), &trapdoor, &query)
                .unwrap();
            opening.coset[0] = Layer::Bytes16(alloc::vec![[0; 16]; opening.coset[0].len()]);
            assert!(!tree.verify_direct(&commitment, message.len(), &query, &opening));
        }
    }

    #[test]
    fn verify_rejects_an_improper_placement_config() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);

        let msg = msg(5, 1);
        let CommitOutput {
            commitment: root,
            trapdoor: td,
        } = tree
            .commit_direct::<Vec<[u8; 32]>>(&(msg.clone()).into())
            .unwrap();
        let opening = tree.open_direct(msg.clone(), &td, &[0]).unwrap();

        // Honest opening, but the verifier is given an (n, placement)
        // no commit can produce (the carried leftovers dangle at the root layer)
        // — reject, don't walk it.
        let dangling = test_tree(&floorplan, &collections, |layer| layer != 0, 1, &SID);
        assert!(!dangling.verify_direct(&root, 5, &[0], &opening));
        // A placement that carries at the root is invalid outright.
        let carries_root = test_tree(&floorplan, &collections, |_| true, 1, &SID);
        assert!(!carries_root.verify_direct(&root, 5, &[0], &opening));
        // Adversarial n beyond capacity is equally improper.
        assert!(!tree.verify_direct(&root, 7, &[0], &opening));
    }

    #[test]
    fn cross_message_openings_do_not_verify() {
        let collections = collections();
        let floorplan = mixed_floorplan();
        let tree = test_tree(&floorplan, &collections, crate::NeverCarry, 1, &SID);

        let msg_a = msg(5, 1);
        let msg_b = msg(5, 100);
        let CommitOutput {
            commitment: root_a, ..
        } = tree
            .commit_direct::<Vec<[u8; 32]>>(&(msg_a).into())
            .unwrap();
        let CommitOutput { trapdoor: td_b, .. } = tree
            .commit_direct::<Vec<[u8; 32]>>(&(msg_b.clone()).into())
            .unwrap();

        let opening = tree.open_direct(msg_b, &td_b, &[2]).unwrap();
        assert!(!tree.verify_direct(&root_a, 5, &[2], &opening));
    }
}
