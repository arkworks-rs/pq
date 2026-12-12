//! Openings equal those of the previous `select_siblings`, which copied the
//! whole stored digest layer whenever a level promoted items.
#![cfg(feature = "sha256")]
#![allow(clippy::unwrap_used)]

use ark_mc::hashers::sha256_byte_layout::{
    collection::{self, AdapterKey, HasherKey, Layer},
    Digest, Rows, Sha256SaltedLeaf, SEPARATOR_LEN,
};
use ark_mc::{
    DirectLeafLayer, Floorplan, MinHashes, NeverCarry, PlacementOracle, Separator, Trapdoor, Tree,
};

/// The previous `select_siblings`, verbatim apart from the alphabet: one
/// digest type throughout.
fn old_select_siblings(
    input: &[Digest],
    digests: &[Digest],
    tracked: &[usize],
    arity: usize,
    carry: bool,
) -> (Vec<Digest>, Option<Vec<Digest>>, Vec<usize>) {
    let width = input.len();
    let remainder = width % arity;
    let vertices = width / arity + usize::from(remainder > 0 && !carry);
    assert!(digests.len() == vertices);
    let mut siblings = Vec::new();
    let mut indices = Vec::new();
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
    let selected = siblings.iter().map(|&i| input[i]).collect();
    let carried = if carry && remainder > 0 {
        let mut next = digests.to_vec();
        next.extend_from_slice(&input[width - remainder..]);
        Some(next)
    } else {
        None
    };
    (selected, carried, indices)
}

/// The previous `collect_coset`.
fn old_coset(
    arities: &[usize],
    message: &[Digest],
    layers: &[Vec<Digest>],
    flags: &[bool],
    q: &[usize],
) -> Vec<Vec<Digest>> {
    let d = arities.len();
    let mut coset = Vec::new();
    let mut carried: Option<Vec<Digest>> = None;
    let mut tracked = q.to_vec();
    let mut j = d;
    while j > 0 {
        j -= 1;
        let arrivals: &[Digest] = match &carried {
            Some(c) => c,
            None => {
                if j + 1 == d {
                    message
                } else {
                    &layers[d - 2 - j]
                }
            }
        };
        let (s, next, idx) =
            old_select_siblings(arrivals, &layers[d - 1 - j], &tracked, arities[j], flags[j]);
        coset.push(s);
        carried = next;
        tracked = idx;
    }
    coset
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn digest(r: &mut Rng) -> Digest {
    core::array::from_fn(|_| r.next() as u8)
}

fn digests(layer: &Layer) -> Vec<Digest> {
    let Layer::Digests(v) = layer;
    v.clone()
}

fn key(a: usize) -> HasherKey {
    match a {
        2 => HasherKey::binary,
        4 => HasherKey::quaternary,
        _ => HasherKey::octal,
    }
}

/// Returns the openings compared, and how many crossed a promoting level.
fn check<P: PlacementOracle + Copy>(
    r: &mut Rng,
    placement: P,
    arities: &[usize],
    cap_width: usize,
) -> (usize, usize) {
    let collection = collection::Collection::default();
    let floorplan = Floorplan::new(
        arities
            .iter()
            .map(|&a| (AdapterKey::Identity, key(a)))
            .collect(),
    );
    let prefix = Separator::prefix(&[3; 32], &[4; 32]).unwrap();
    let direct = Tree::<SEPARATOR_LEN, _, DirectLeafLayer<Vec<Digest>>, _>::direct(
        cap_width,
        &collection,
        &floorplan,
        placement,
        prefix,
    )
    .unwrap();
    let leaf = Sha256SaltedLeaf::<16, 16, 115>;
    let rows = Rows::<16>;
    let based = Tree::based(
        &rows,
        cap_width,
        &collection,
        &floorplan,
        &leaf,
        placement,
        prefix,
    )
    .unwrap();
    let capacity = arities.iter().product::<usize>() * cap_width;
    let (mut checked, mut promoting) = (0, 0);
    for _ in 0..8 {
        let n = 1 + r.below(capacity.min(300));
        let Some(flags) = direct.placement_for(n) else {
            continue;
        };
        let message: Vec<Digest> = (0..n).map(|_| digest(r)).collect();
        let committed = direct
            .commit_direct::<Vec<Digest>>(&message.clone().into())
            .unwrap();
        let layers: Vec<Vec<Digest>> = committed.trapdoor.layers.iter().map(digests).collect();

        let symbols: Vec<[u8; 16]> = (0..n)
            .map(|_| core::array::from_fn(|_| r.next() as u8))
            .collect();
        let salts: Vec<[u8; 16]> = (0..n)
            .map(|_| core::array::from_fn(|_| r.next() as u8))
            .collect();
        let hidden = based
            .commit_based::<[u8; 16], Vec<Digest>>(&symbols, &salts)
            .unwrap();
        let hidden_layers: Vec<Vec<Digest>> = hidden.trapdoor.layers.iter().map(digests).collect();

        for _ in 0..6 {
            let mut q: Vec<usize> = match r.below(3) {
                0 => vec![r.below(n)],
                1 => (0..n).filter(|_| r.below(4) == 0).collect(),
                _ => vec![n - 1],
            };
            if q.is_empty() {
                q.push(r.below(n));
            }
            let opening = direct
                .open_direct(message.clone(), &committed.trapdoor, &q)
                .unwrap();
            let got: Vec<Vec<Digest>> = opening.coset.iter().map(digests).collect();
            assert_eq!(
                got,
                old_coset(arities, &message, &layers, &flags, &q),
                "direct {arities:?} n {n} q {q:?}"
            );
            assert!(direct.verify_direct(&committed.commitment, n, &q, &opening));

            let values: Vec<[u8; 16]> = q.iter().map(|&i| symbols[i]).collect();
            let opening = based.open_based(&values, &hidden.trapdoor, &q).unwrap();
            let got: Vec<Vec<Digest>> = opening.coset.iter().map(digests).collect();
            assert_eq!(
                got,
                old_coset(arities, &hidden_layers[0], &hidden_layers[1..], &flags, &q),
                "based {arities:?} n {n} q {q:?}"
            );
            assert!(based.verify_based(&hidden.commitment, n, &q, &opening));
            checked += 1;
            promoting += usize::from(flags.contains(&true));
        }
        let _: &Trapdoor<(), Layer> = &committed.trapdoor;
    }
    (checked, promoting)
}

#[test]
fn openings_equal_the_previous_implementation() {
    let mut r = Rng(0x2545_f491_4f6c_dd1d);
    let (mut checked, mut promoting) = (0, 0);
    for _ in 0..300 {
        let depth = 1 + r.below(4);
        let arities: Vec<usize> = (0..depth).map(|_| [2, 4, 8][r.below(3)]).collect();
        let cap_width = 1 + r.below(4);
        for (c, p) in [
            check(&mut r, MinHashes, &arities, cap_width),
            check(&mut r, NeverCarry, &arities, cap_width),
        ] {
            checked += c;
            promoting += p;
        }
    }
    assert!(checked > 1000 && promoting > 300, "{checked} {promoting}");
}
