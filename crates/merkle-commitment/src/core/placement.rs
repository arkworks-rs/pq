//! Placement: at each level, whether leftover arrivals are closed into one
//! padded vertex or promoted, unhashed, to the level above.
//!
//! A placement is a public function of the message length and the tree
//! configuration. Commit, open and verify each recompute it, so it never
//! travels with a proof. Position binding holds for every placement; the
//! choice only affects cost.

#![allow(
    clippy::manual_is_multiple_of,
    reason = "kept in the form the Lean extraction translates"
)]
use alloc::vec::Vec;

/// What a placement may depend on, besides the message length.
#[derive(Clone, Copy, Debug)]
pub struct PlacementInputs<'a> {
    /// Arity of each level; index 0 is the top level.
    pub arities: &'a [usize],
    /// Whether leftovers of each level may be promoted: the level above must
    /// accept this level's arrivals unchanged. Always `false` at index 0.
    pub carry_allowed: &'a [bool],
    /// Maximum number of digests in the cap.
    pub cap_width: usize,
}

/// Chooses the carry flag of every level.
pub trait PlacementOracle {
    /// The carry flag of `level` for a placement that ignores the message
    /// length. Length-dependent placements return `false` here and override
    /// [`PlacementOracle::resolve`].
    fn place(&self, level: usize) -> bool;

    /// The carry flag of every level for a message of `message_len` symbols,
    /// index 0 being the top level.
    fn resolve(&self, inputs: &PlacementInputs<'_>, message_len: usize) -> Vec<bool> {
        let _ = message_len;
        placement_flags(self, inputs.arities.len())
    }
}

fn placement_flags<P: PlacementOracle + ?Sized>(oracle: &P, depth: usize) -> Vec<bool> {
    let mut flags = Vec::with_capacity(depth);
    let mut level = 0;
    while level < depth {
        flags.push(oracle.place(level));
        level += 1;
    }
    flags
}

/// Close every partial group at its current level: the ordinary padded tree.
#[derive(Clone, Copy, Debug, Default)]
pub struct NeverCarry;
impl PlacementOracle for NeverCarry {
    #[inline]
    fn place(&self, _: usize) -> bool {
        false
    }
}

/// The placement with the fewest hash evaluations among all valid placements
/// for the given message length; see [`min_hashes`]. Falls back to the padded
/// tree when no placement is valid, so that validation reports the failure.
#[derive(Clone, Copy, Debug, Default)]
pub struct MinHashes;
impl PlacementOracle for MinHashes {
    #[inline]
    fn place(&self, _: usize) -> bool {
        false
    }

    fn resolve(&self, inputs: &PlacementInputs<'_>, message_len: usize) -> Vec<bool> {
        // With no promotable remainder the all-close placement is the only
        // choice (and is also the fallback if the cap is too small).
        if only_close(inputs.arities, inputs.carry_allowed, message_len) {
            return alloc::vec![false; inputs.arities.len()];
        }
        match min_hashes(inputs, None, message_len) {
            Some((flags, _)) => flags,
            None => alloc::vec![false; inputs.arities.len()],
        }
    }
}

fn only_close(arities: &[usize], carry_allowed: &[bool], mut width: usize) -> bool {
    let mut level = arities.len();
    let mut forced = level == carry_allowed.len();
    while level > 1 && forced {
        level -= 1;
        let arity = arities[level];
        if arity == 0 {
            forced = false;
        } else {
            let remainder = width % arity;
            if remainder != 0 && carry_allowed[level] {
                forced = false;
            }
            width = width / arity + usize::from(remainder != 0);
        }
    }
    forced
}

/// One carry flag per level, with the top level at index zero.
impl PlacementOracle for &[bool] {
    #[inline]
    fn place(&self, level: usize) -> bool {
        self[level]
    }

    fn resolve(&self, inputs: &PlacementInputs<'_>, _: usize) -> Vec<bool> {
        self[..inputs.arities.len()].to_vec()
    }
}

// Test fixtures can express arbitrary placements without putting Fn bounds
// into the extracted library API.
#[cfg(test)]
impl<F: Fn(usize) -> bool> PlacementOracle for F {
    fn place(&self, level: usize) -> bool {
        self(level)
    }
}

/// Number of hashed vertices at a level and the arrival width of the level above.
#[inline]
fn level_step(width: usize, arity: usize, carry: bool) -> (usize, usize) {
    let full = width / arity;
    let remainder = width % arity;
    if carry {
        (full, full + remainder)
    } else {
        let vertices = full + usize::from(remainder > 0);
        (vertices, vertices)
    }
}

/// Total weighted hash evaluations of a placement, or `None` if it is invalid
/// (an arity of zero, a forbidden carry, or more top digests than the cap holds).
pub fn hash_cost(
    inputs: &PlacementInputs<'_>,
    weights: Option<&[u64]>,
    flags: &[bool],
    message_len: usize,
) -> Option<u64> {
    let depth = inputs.arities.len();
    if depth == 0 || flags.len() != depth || inputs.carry_allowed.len() != depth || message_len == 0
    {
        return None;
    }
    let mut width = message_len;
    let mut total = 0u64;
    let mut level = depth;
    let mut top_vertices = 0;
    while level > 0 {
        level -= 1;
        let arity = inputs.arities[level];
        if arity == 0 {
            return None;
        }
        let carry = flags[level] && width % arity > 0;
        if carry && (level == 0 || !inputs.carry_allowed[level]) {
            return None;
        }
        let (vertices, next) = level_step(width, arity, carry);
        let weight = match weights {
            Some(weights) => weights[level],
            None => 1,
        };
        total = total.checked_add(weight.checked_mul(vertices as u64)?)?;
        width = next;
        top_vertices = vertices;
    }
    if top_vertices <= inputs.cap_width {
        Some(total)
    } else {
        None
    }
}

/// The valid placement minimising total hash evaluations, with its cost.
///
/// `weights[j]` is the cost of one evaluation of level `j`'s hasher; `None`
/// counts every evaluation as one. Returns `None` when no placement is valid
/// for this message length.
///
/// # Method
///
/// Closing `r` leftovers costs one evaluation now and sends one item up;
/// promoting them costs nothing now and sends `r` items up. Neither choice
/// dominates in general, so the optimum is found exactly, by dynamic
/// programming over `(level, arrival width)`.
///
/// The arrival widths reachable at a level lie in a window of fewer than
/// twice the largest arity, because each level divides the window by its
/// arity and widens it by less than its arity. The table therefore has
/// `O(depth * max_arity)` entries and the running time is
/// `O(depth * max_arity * log(max_arity))`.
///
/// Ties are broken towards closing, scanning from the bottom level upwards,
/// so the result is a deterministic function of its arguments.
pub fn min_hashes(
    inputs: &PlacementInputs<'_>,
    weights: Option<&[u64]>,
    message_len: usize,
) -> Option<(Vec<bool>, u64)> {
    let depth = inputs.arities.len();
    if depth == 0 || inputs.carry_allowed.len() != depth || message_len == 0 {
        return None;
    }
    if let Some(weights) = weights {
        if weights.len() != depth {
            return None;
        }
    }
    if inputs.arities.contains(&0) {
        return None;
    }
    min_hashes_valid(
        inputs.arities,
        inputs.carry_allowed,
        inputs.cap_width,
        weights,
        message_len,
    )
}

fn min_hashes_valid(
    arities: &[usize],
    carry_allowed: &[bool],
    cap_width: usize,
    weights: Option<&[u64]>,
    message_len: usize,
) -> Option<(Vec<bool>, u64)> {
    let depth = arities.len();
    let widths = reachable_widths(arities, carry_allowed, message_len);
    // Backward pass: the cheapest completion from each reachable width.
    let mut best: Vec<Vec<Option<u64>>> = Vec::with_capacity(depth);
    let mut carry_choice: Vec<Vec<bool>> = Vec::with_capacity(depth);
    let mut level = 0;
    while level < depth {
        let arity = arities[level];
        let weight = match weights {
            Some(w) => w[level],
            None => 1,
        };
        let mut costs = Vec::with_capacity(widths[level].len());
        let mut choices = Vec::with_capacity(widths[level].len());
        let mut t = 0;
        while t < widths[level].len() {
            let width = widths[level][t];
            let close = completion(
                width, arity, false, weight, cap_width, level, &widths, &best,
            );
            let carry = if level > 0 && carry_allowed[level] && width % arity != 0 {
                completion(width, arity, true, weight, cap_width, level, &widths, &best)
            } else {
                None
            };
            let (cost, choice) = match (close, carry) {
                (Some(close), Some(carry)) if carry < close => (Some(carry), true),
                (None, Some(carry)) => (Some(carry), true),
                (close, _) => (close, false),
            };
            costs.push(cost);
            choices.push(choice);
            t += 1;
        }
        best.push(costs);
        carry_choice.push(choices);
        level += 1;
    }

    // Read the choices back along the optimal path.
    let total = best[depth - 1][0]?;
    let mut flags = alloc::vec![false; depth];
    let mut width = message_len;
    let mut level = depth;
    while level > 0 {
        level -= 1;
        let slot = widths[level].binary_search(&width).ok()?;
        let carry = carry_choice[level][slot];
        flags[level] = carry;
        width = level_step(width, arities[level], carry).1;
    }
    Some((flags, total))
}

/// `sorted` with `value` added, keeping it strictly increasing: the same
/// list as pushing `value`, sorting and removing duplicates. Written as plain
/// loops so the Lean extraction translates it, rather than relying on
/// hand-written models of `sort_unstable` and `dedup`.
fn insert_sorted(sorted: &[usize], value: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(sorted.len() + 1);
    let mut i = 0;
    let mut below = true;
    while below && i < sorted.len() {
        if sorted[i] < value {
            out.push(sorted[i]);
            i += 1;
        } else {
            below = false;
        }
    }
    if i == sorted.len() || sorted[i] != value {
        out.push(value);
    }
    while i < sorted.len() {
        out.push(sorted[i]);
        i += 1;
    }
    out
}

fn reachable_widths(
    arities: &[usize],
    carry_allowed: &[bool],
    message_len: usize,
) -> Vec<Vec<usize>> {
    let depth = arities.len();
    // Forward pass, bottom level first: the sorted arrival widths reachable at each level.
    let mut widths: Vec<Vec<usize>> = alloc::vec![Vec::new(); depth];
    widths[depth - 1].push(message_len);
    let mut level = depth - 1;
    while level > 0 {
        let arity = arities[level];
        let mut next = Vec::new();
        let mut t = 0;
        while t < widths[level].len() {
            let width = widths[level][t];
            next = insert_sorted(&next, level_step(width, arity, false).1);
            if carry_allowed[level] && width % arity != 0 {
                next = insert_sorted(&next, level_step(width, arity, true).1);
            }
            t += 1;
        }
        widths[level - 1] = next;
        level -= 1;
    }

    widths
}

#[allow(
    clippy::too_many_arguments,
    reason = "a plain function rather than a struct of arguments, the form the Lean extraction models"
)]
#[inline]
fn completion(
    width: usize,
    arity: usize,
    carry: bool,
    weight: u64,
    cap_width: usize,
    level: usize,
    widths: &[Vec<usize>],
    best: &[Vec<Option<u64>>],
) -> Option<u64> {
    let (vertices, next) = level_step(width, arity, carry);
    let here = weight.checked_mul(vertices as u64)?;
    if level == 0 {
        if vertices <= cap_width {
            Some(here)
        } else {
            None
        }
    } else {
        let slot = widths[level - 1].binary_search(&next).ok()?;
        here.checked_add(best[level - 1][slot]?)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        hash_cost, insert_sorted, min_hashes, MinHashes, PlacementInputs, PlacementOracle,
    };
    use alloc::vec::Vec;

    /// `insert_sorted` agrees with push, sort, dedup on every list over a
    /// small alphabet, inserted in every order.
    #[test]
    fn insert_sorted_is_sort_dedup() {
        for code in 0..6usize.pow(5) {
            let values: Vec<usize> = (0..5).map(|k| code / 6usize.pow(k) % 6).collect();
            for len in 0..=values.len() {
                let mut ours = Vec::new();
                for &value in &values[..len] {
                    ours = insert_sorted(&ours, value);
                }
                let mut expected = values[..len].to_vec();
                expected.sort_unstable();
                expected.dedup();
                assert_eq!(ours, expected, "values {:?}", &values[..len]);
            }
        }
    }

    /// Cheapest cost over every one of the `2^depth` flag vectors.
    fn brute_force(
        inputs: &PlacementInputs<'_>,
        weights: Option<&[u64]>,
        message_len: usize,
    ) -> Option<u64> {
        let depth = inputs.arities.len();
        let mut best = None;
        for mask in 0u32..(1 << depth) {
            let flags: Vec<bool> = (0..depth).map(|j| mask >> j & 1 == 1).collect();
            if let Some(cost) = hash_cost(inputs, weights, &flags, message_len) {
                best = Some(best.map_or(cost, |b: u64| b.min(cost)));
            }
        }
        best
    }

    fn check(arities: &[usize], carry_allowed: &[bool], cap_width: usize, weights: Option<&[u64]>) {
        let inputs = PlacementInputs {
            arities,
            carry_allowed,
            cap_width,
        };
        let capacity: usize = arities.iter().product::<usize>() * cap_width;
        for message_len in 1..=(capacity + 2).min(700) {
            let expected = brute_force(&inputs, weights, message_len);
            let found = min_hashes(&inputs, weights, message_len);
            assert_eq!(
                found.as_ref().map(|(_, cost)| *cost),
                expected,
                "arities {arities:?} cap {cap_width} n {message_len}"
            );
            if weights.is_none() {
                let flags = found
                    .as_ref()
                    .map(|(flags, _)| flags.clone())
                    .unwrap_or_else(|| alloc::vec![false; arities.len()]);
                assert_eq!(MinHashes.resolve(&inputs, message_len), flags);
            }
            if let Some((flags, cost)) = found {
                assert_eq!(hash_cost(&inputs, weights, &flags, message_len), Some(cost));
                assert!(!flags[0]);
            }
        }
    }

    #[test]
    fn matches_exhaustive_search() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |bound: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % bound
        };
        for _ in 0..300 {
            let depth = 1 + next(6) as usize;
            let arities: Vec<usize> = (0..depth).map(|_| 1 + next(6) as usize).collect();
            let mut carry_allowed: Vec<bool> = (0..depth).map(|_| next(4) != 0).collect();
            carry_allowed[0] = false;
            let weights: Vec<u64> = (0..depth).map(|_| 1 + next(9)).collect();
            let cap_width = 1 + next(4) as usize;
            check(&arities, &carry_allowed, cap_width, None);
            check(&arities, &carry_allowed, cap_width, Some(&weights));
        }
    }

    /// With arity two throughout, promoting odd items out removes the padded
    /// vertices: at most `n` hashes (the `n - 1` merges of a binary tree, plus
    /// one single-child top vertex when the depth exceeds what `n` needs).
    #[test]
    fn binary_trees_avoid_padding() {
        let arities = [2usize; 10];
        let mut carry_allowed = [true; 10];
        carry_allowed[0] = false;
        let inputs = PlacementInputs {
            arities: &arities,
            carry_allowed: &carry_allowed,
            cap_width: 1,
        };
        for message_len in 1..=1024usize {
            let (_, cost) = min_hashes(&inputs, None, message_len).unwrap();
            let padded = hash_cost(&inputs, None, &[false; 10], message_len).unwrap();
            assert!(cost <= message_len as u64 && cost <= padded);
        }
        assert_eq!(min_hashes(&inputs, None, 513).unwrap().1, 512);
        assert_eq!(hash_cost(&inputs, None, &[false; 10], 513), Some(521));
    }

    /// The scheme document's example: neither always closing nor promoting
    /// whenever possible is optimal in general.
    #[test]
    fn document_example() {
        // Bottom arity 5, then three levels of arity 2; index 0 is the top.
        let arities = [2usize, 2, 2, 5];
        let carry_allowed = [false, true, true, true];
        let inputs = PlacementInputs {
            arities: &arities,
            carry_allowed: &carry_allowed,
            cap_width: 1,
        };
        assert_eq!(hash_cost(&inputs, None, &[false; 4], 19), Some(8));
        assert_eq!(
            hash_cost(&inputs, None, &[false, false, true, true], 19),
            Some(9)
        );
        assert_eq!(min_hashes(&inputs, None, 19).unwrap().1, 8);
    }

    /// The reachable-width window stays small even at the largest arity.
    #[test]
    fn large_arities_stay_cheap() {
        let arities = [255usize, 2, 255, 3, 255];
        let carry_allowed = [false, true, true, true, true];
        let inputs = PlacementInputs {
            arities: &arities,
            carry_allowed: &carry_allowed,
            cap_width: 4,
        };
        let (flags, cost) = min_hashes(&inputs, None, 99_000_017).unwrap();
        assert_eq!(hash_cost(&inputs, None, &flags, 99_000_017), Some(cost));
    }
}
