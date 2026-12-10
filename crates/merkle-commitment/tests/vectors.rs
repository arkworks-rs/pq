//! Frozen whole-tree vectors, negative vectors isolating each verifier
//! check, bit-flip tests and a panic-freedom test.
//!
//! The `.hex` files under `tests/vectors/` were generated once by the ignored
//! test `regenerate_vectors` and committed. They must never be regenerated to
//! make a test pass: a mismatch means the hashed bytes changed.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test and benchmark code"
)]

use ark_hashers::{BatchCompression, Sha256};
use ark_mc::hashers::blake3_byte_layout::{
    collection28, Blake3Config, Blake3HidingConfig, Blake3Leaf, Digest28,
};
use ark_mc::hashers::sha256_byte_layout::{
    collection, Digest, Sha256Config, Sha256HidingConfig, Sha256SaltedLeaf,
};

const PID: [u8; 32] = [0x11; 32];
const SID: [u8; 32] = [0x22; 32];
const LENS: [usize; 8] = [1, 2, 3, 7, 8, 9, 100, 700];

type ShaLeaf = Sha256SaltedLeaf<32, 32, { 83 + 32 + 32 }>;
type B3Leaf = Blake3Leaf<28, 8, 28, 64>;

fn symbol(i: usize) -> Digest {
    Sha256::<8>.compress(&(i as u64).to_le_bytes())
}
fn symbol28(i: usize) -> Digest28 {
    core::array::from_fn(|b| symbol(i)[b])
}
fn message(len: usize) -> Vec<Digest> {
    (0..len).map(symbol).collect()
}
fn message28(len: usize) -> Vec<Digest28> {
    (0..len).map(symbol28).collect()
}
fn salts32(len: usize) -> Vec<[u8; 32]> {
    (0..len).map(|i| [i as u8; 32]).collect()
}
fn salts8(len: usize) -> Vec<[u8; 8]> {
    (0..len).map(|i| [i as u8; 8]).collect()
}
fn query(len: usize) -> Vec<usize> {
    let mut q = vec![0, len / 2, len - 1];
    q.dedup();
    q
}

fn sha2() -> Sha256Config {
    Sha256Config::arity2(&PID, &SID, 10, 1)
}
fn sha8() -> Sha256Config {
    Sha256Config::arity8(&PID, &SID, 4, 1)
}
fn sha_hiding() -> Sha256HidingConfig<ShaLeaf, 32> {
    Sha256HidingConfig::arity2(&PID, &SID, 10, 1, ShaLeaf::default())
}
fn b3() -> Blake3Config {
    Blake3Config::arity2(&PID, &SID, 10, 1)
}
fn b3_hiding() -> Blake3HidingConfig<B3Leaf, 28> {
    Blake3HidingConfig::arity2(&PID, &SID, 10, 1, B3Leaf::default())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
fn flat<const N: usize>(items: &[[u8; N]]) -> Vec<u8> {
    items.iter().flatten().copied().collect()
}
fn sha_coset(coset: &[collection::Layer]) -> Vec<u8> {
    coset
        .iter()
        .flat_map(|l| {
            let collection::Layer::Digests(d) = l;
            flat(d)
        })
        .collect()
}
fn b3_coset(coset: &[collection28::Layer]) -> Vec<u8> {
    coset
        .iter()
        .flat_map(|l| {
            let collection28::Layer::Digests(d) = l;
            flat(d)
        })
        .collect()
}
fn line(name: &str, len: usize, cap: &[u8], q: &[usize], opening: &[u8]) -> String {
    let q: Vec<String> = q.iter().map(|i| i.to_string()).collect();
    format!(
        "{name} {len} {} {} {}\n",
        hex(cap),
        q.join(","),
        hex(opening)
    )
}

/// One line per (configuration, length): every case committed, opened and
/// checked to verify before it is written.
fn compute() -> Vec<(&'static str, String)> {
    let mut files = Vec::new();
    for (name, config) in [("sha256-arity2", sha2()), ("sha256-arity8", sha8())] {
        let tree = config.tree().unwrap();
        let mut out = String::new();
        for len in LENS {
            let m = message(len);
            let c = tree
                .commit_direct::<Vec<Digest>>(&m.clone().into())
                .unwrap();
            let q = query(len);
            let o = tree.open_direct(m, &c.trapdoor, &q).unwrap();
            assert!(tree.verify_direct(&c.commitment, len, &q, &o));
            let mut bytes = flat(&o.values);
            bytes.extend(sha_coset(&o.coset));
            out += &line(name, len, &flat(&c.commitment), &q, &bytes);
        }
        files.push((name, out));
    }
    {
        let config = sha_hiding();
        let tree = config.tree().unwrap();
        let mut out = String::new();
        for len in LENS {
            let (m, s) = (message(len), salts32(len));
            let c = tree.commit_based::<_, Vec<Digest>>(&m, &s).unwrap();
            let q = query(len);
            let values: Vec<Digest> = q.iter().map(|&i| m[i]).collect();
            let o = tree.open_based(&values, &c.trapdoor, &q).unwrap();
            assert!(tree.verify_based(&c.commitment, len, &q, &o));
            let mut bytes = flat(&o.values);
            bytes.extend(flat(&o.salts));
            bytes.extend(sha_coset(&o.coset));
            out += &line(
                "sha256-hiding-arity2",
                len,
                &flat(&c.commitment),
                &q,
                &bytes,
            );
        }
        files.push(("sha256-hiding-arity2", out));
    }
    {
        let config = b3();
        let tree = config.tree().unwrap();
        let mut out = String::new();
        for len in LENS {
            let m = message28(len);
            let c = tree
                .commit_direct::<Vec<Digest28>>(&m.clone().into())
                .unwrap();
            let q = query(len);
            let o = tree.open_direct(m, &c.trapdoor, &q).unwrap();
            assert!(tree.verify_direct(&c.commitment, len, &q, &o));
            let mut bytes = flat(&o.values);
            bytes.extend(b3_coset(&o.coset));
            out += &line("blake3-arity2", len, &flat(&c.commitment), &q, &bytes);
        }
        files.push(("blake3-arity2", out));
    }
    {
        let config = b3_hiding();
        let tree = config.tree().unwrap();
        let mut out = String::new();
        for len in LENS {
            let (m, s) = (message28(len), salts8(len));
            let c = tree.commit_based::<_, Vec<Digest28>>(&m, &s).unwrap();
            let q = query(len);
            let values: Vec<Digest28> = q.iter().map(|&i| m[i]).collect();
            let o = tree.open_based(&values, &c.trapdoor, &q).unwrap();
            assert!(tree.verify_based(&c.commitment, len, &q, &o));
            let mut bytes = flat(&o.values);
            bytes.extend(flat(&o.salts));
            bytes.extend(b3_coset(&o.coset));
            out += &line(
                "blake3-hiding-arity2",
                len,
                &flat(&c.commitment),
                &q,
                &bytes,
            );
        }
        files.push(("blake3-hiding-arity2", out));
    }
    files
}

fn path(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/vectors/{name}.hex"))
}

#[test]
#[ignore = "writes the frozen vectors; run once, never to make a test pass"]
fn regenerate_vectors() {
    for (name, text) in compute() {
        std::fs::write(path(name), text).unwrap();
    }
}

#[test]
fn frozen_vectors() {
    for (name, text) in compute() {
        let frozen = std::fs::read_to_string(path(name))
            .unwrap_or_else(|e| panic!("missing vector file {name}: {e}"));
        assert!(
            frozen == text,
            "vector mismatch in {name}: the hashed bytes changed"
        );
    }
}

// ---------------------------------------------------------------- negative

#[test]
fn negative_vectors_direct() {
    let config = sha2();
    let tree = config.tree().unwrap();
    for len in [9, 700] {
        let m = message(len);
        let c = tree
            .commit_direct::<Vec<Digest>>(&m.clone().into())
            .unwrap();
        let cap = &c.commitment;
        let q = query(len);
        let open = |q: &[usize]| tree.open_direct(m.clone(), &c.trapdoor, q).unwrap();
        let ok = open(&q);
        assert!(tree.verify_direct(cap, len, &q, &ok));

        let mut o = open(&q);
        o.values[1][0] ^= 1;
        assert!(
            !tree.verify_direct(cap, len, &q, &o),
            "changed value accepted"
        );

        for row in 0..ok.coset.len() {
            let collection::Layer::Digests(items) = &ok.coset[row];
            if items.is_empty() {
                continue;
            }
            let mut o = open(&q);
            let collection::Layer::Digests(items) = &mut o.coset[row];
            items[0][5] ^= 0x80;
            assert!(
                !tree.verify_direct(cap, len, &q, &o),
                "changed coset digest accepted"
            );
            let mut o = open(&q);
            let collection::Layer::Digests(items) = &mut o.coset[row];
            items.remove(0);
            assert!(
                !tree.verify_direct(cap, len, &q, &o),
                "removed coset digest accepted"
            );
        }
        let mut o = open(&q);
        let collection::Layer::Digests(items) = &mut o.coset[0];
        items.push([3; 32]);
        assert!(
            !tree.verify_direct(cap, len, &q, &o),
            "extra coset digest accepted"
        );

        let mut bad_cap = cap.clone();
        bad_cap[0][31] ^= 1;
        assert!(
            !tree.verify_direct(&bad_cap, len, &q, &ok),
            "changed cap accepted"
        );
        let mut wide = cap.clone();
        wide.push([0; 32]);
        assert!(
            !tree.verify_direct(&wide, len, &q, &ok),
            "wide cap accepted"
        );
        assert!(
            !tree.verify_direct(&Vec::new(), len, &q, &ok),
            "empty cap accepted"
        );

        assert!(
            !tree.verify_direct(cap, len - 1, &q, &ok),
            "length - 1 accepted"
        );
        assert!(
            !tree.verify_direct(cap, len + 1, &q, &ok),
            "length + 1 accepted"
        );

        let mut unsorted = q.clone();
        unsorted.reverse();
        assert!(
            !tree.verify_direct(cap, len, &unsorted, &ok),
            "unsorted query accepted"
        );
        let repeated = vec![q[0], q[0], q[1]];
        assert!(
            !tree.verify_direct(cap, len, &repeated, &ok),
            "repeated query accepted"
        );
        let mut out_of_range = q.clone();
        *out_of_range.last_mut().unwrap() = len;
        assert!(
            !tree.verify_direct(cap, len, &out_of_range, &ok),
            "out-of-range query accepted"
        );
        assert!(
            !tree.verify_direct(cap, len, &[], &ok),
            "empty query accepted"
        );

        let other_q = vec![1, len / 2 + 1, len - 2];
        assert!(
            !tree.verify_direct(cap, len, &other_q, &ok),
            "opening for another query accepted"
        );
    }
}

#[test]
fn negative_vectors_salt() {
    let config = sha_hiding();
    let tree = config.tree().unwrap();
    for len in [9, 700] {
        let (m, s) = (message(len), salts32(len));
        let c = tree.commit_based::<_, Vec<Digest>>(&m, &s).unwrap();
        let q = query(len);
        let values: Vec<Digest> = q.iter().map(|&i| m[i]).collect();
        let mut o = tree.open_based(&values, &c.trapdoor, &q).unwrap();
        assert!(tree.verify_based(&c.commitment, len, &q, &o));
        o.salts[0][0] ^= 1;
        assert!(
            !tree.verify_based(&c.commitment, len, &q, &o),
            "changed salt accepted"
        );
    }
}

// ---------------------------------------------------------------- bit flips

fn flip_each<const N: usize>(
    items: &mut [[u8; N]],
    mut rejected: impl FnMut(&mut [[u8; N]]) -> bool,
) {
    for i in 0..items.len() {
        for byte in 0..N {
            for bit in 0..8 {
                items[i][byte] ^= 1 << bit;
                assert!(
                    rejected(items),
                    "flip of item {i} byte {byte} bit {bit} accepted"
                );
                items[i][byte] ^= 1 << bit;
            }
        }
    }
}

#[test]
fn every_bit_flip_is_rejected_direct() {
    let config = sha2();
    let tree = config.tree().unwrap();
    for len in [9, 700] {
        let m = message(len);
        let c = tree
            .commit_direct::<Vec<Digest>>(&m.clone().into())
            .unwrap();
        let q = query(len);
        let mut o = tree.open_direct(m, &c.trapdoor, &q).unwrap();
        let mut cap = c.commitment.clone();
        flip_each(&mut cap, |cap| {
            !tree.verify_direct(&cap.to_vec(), len, &q, &o)
        });
        let mut values = o.values.clone();
        flip_each(&mut values, |v| {
            o.values = v.to_vec();
            !tree.verify_direct(&cap, len, &q, &o)
        });
        o.values = values;
        for row in 0..o.coset.len() {
            let collection::Layer::Digests(items) = o.coset[row].clone();
            let mut items = items;
            flip_each(&mut items, |d| {
                o.coset[row] = collection::Layer::Digests(d.to_vec());
                !tree.verify_direct(&cap, len, &q, &o)
            });
            o.coset[row] = collection::Layer::Digests(items);
        }
        assert!(tree.verify_direct(&cap, len, &q, &o));
    }
}

#[test]
fn every_bit_flip_is_rejected_salts() {
    let config = sha_hiding();
    let tree = config.tree().unwrap();
    for len in [9, 700] {
        let (m, s) = (message(len), salts32(len));
        let c = tree.commit_based::<_, Vec<Digest>>(&m, &s).unwrap();
        let q = query(len);
        let values: Vec<Digest> = q.iter().map(|&i| m[i]).collect();
        let mut o = tree.open_based(&values, &c.trapdoor, &q).unwrap();
        let mut salts = o.salts.clone();
        flip_each(&mut salts, |s| {
            o.salts = s.to_vec();
            !tree.verify_based(&c.commitment, len, &q, &o)
        });
        o.salts = salts;
        assert!(tree.verify_based(&c.commitment, len, &q, &o));
    }
}

// ---------------------------------------------------------------- panics

struct XorShift(u64);
impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        core::array::from_fn(|_| self.next() as u8)
    }
}

/// A claimed length: small, near a power of two, or anywhere in `usize`.
fn random_len(r: &mut XorShift) -> usize {
    match r.below(3) {
        0 => r.below(1100) as usize,
        1 => (1usize << r.below(64))
            .wrapping_add(r.below(3) as usize)
            .wrapping_sub(1),
        _ => r.next() as usize,
    }
}
fn random_query(r: &mut XorShift, len: usize) -> Vec<usize> {
    let mut q: Vec<usize> = (0..r.below(5))
        .map(|_| {
            if len > 0 && r.below(4) > 0 {
                r.below(len as u64) as usize
            } else {
                r.next() as usize
            }
        })
        .collect();
    if r.below(3) > 0 {
        q.sort_unstable();
        q.dedup();
    }
    q
}

/// Structurally random openings (random length of every field, random
/// bytes, random claimed length and query) are rejected without panicking.
#[test]
fn random_openings_do_not_panic() {
    let mut r = XorShift(0x9e37_79b9_7f4a_7c15);
    let sha = sha2();
    let sha_tree = sha.tree().unwrap();
    let hiding = sha_hiding();
    let hiding_tree = hiding.tree().unwrap();
    // A deep tree, so claimed lengths above 2^56 can pass placement validation.
    let deep = Blake3Config::arity2(&PID, &SID, 60, 1);
    let deep_tree = deep.tree().unwrap();
    for case in 0..2000 {
        let len = random_len(&mut r);
        let q = random_query(&mut r, len);
        let rows = r.below(13) as usize;
        match case % 3 {
            0 => {
                let o = ark_mc::Opening::<Vec<Digest>, (), collection::Layer> {
                    values: (0..r.below(5)).map(|_| r.bytes()).collect(),
                    salts: vec![(); r.below(5) as usize],
                    coset: (0..rows)
                        .map(|_| {
                            collection::Layer::Digests((0..r.below(4)).map(|_| r.bytes()).collect())
                        })
                        .collect(),
                };
                let cap: Vec<Digest> = (0..r.below(3)).map(|_| r.bytes()).collect();
                let _ = sha_tree.verify_direct(&cap, len, &q, &o);
            }
            1 => {
                let o = ark_mc::Opening::<Vec<Digest>, [u8; 32], collection::Layer> {
                    values: (0..r.below(5)).map(|_| r.bytes()).collect(),
                    salts: (0..r.below(5)).map(|_| r.bytes()).collect(),
                    coset: (0..rows)
                        .map(|_| {
                            collection::Layer::Digests((0..r.below(4)).map(|_| r.bytes()).collect())
                        })
                        .collect(),
                };
                let cap: Vec<Digest> = (0..r.below(3)).map(|_| r.bytes()).collect();
                let _ = hiding_tree.verify_based(&cap, len, &q, &o);
            }
            _ => {
                let rows = r.below(62) as usize;
                let o = ark_mc::Opening::<Vec<Digest28>, (), collection28::Layer> {
                    values: (0..q.len()).map(|_| r.bytes()).collect(),
                    salts: vec![(); q.len()],
                    coset: (0..rows)
                        .map(|_| {
                            collection28::Layer::Digests(
                                (0..r.below(3)).map(|_| r.bytes()).collect(),
                            )
                        })
                        .collect(),
                };
                let cap: Vec<Digest28> = (0..r.below(2)).map(|_| r.bytes()).collect();
                let _ = deep_tree.verify_direct(&cap, len, &q, &o);
            }
        }
    }
}

/// BLAKE3 writes the vertex index in 7 bytes and asserts it fits. A claimed
/// length above 2^56 passes placement validation on a deep enough tree, so a
/// verifier must reject such an opening, not panic. Found by this plan's
/// package B; before the fix the shapes below reached the assert.
#[test]
fn blake3_verify_does_not_panic_on_indices_above_2_pow_56() {
    let config = Blake3HidingConfig::arity2(&PID, &SID, 60, 1, B3Leaf::default());
    let tree = config.tree().unwrap();
    let len = 1usize << 57;
    // The shape alone admits this length; the tree's 2^56 limit refuses it.
    assert!(ark_mc::tree::valid_placement(
        1,
        &[2; 60],
        &[false; 60],
        len
    ));
    assert!(!tree.is_valid_placement(len));
    let o = ark_mc::Opening::<Vec<Digest28>, [u8; 8], collection28::Layer> {
        values: vec![[0; 28]],
        salts: vec![[0; 8]],
        coset: (0..60)
            .map(|_| collection28::Layer::Digests(vec![[0; 28]]))
            .collect(),
    };
    assert!(!tree.verify_based(&vec![[0u8; 28]], len, &[1usize << 56], &o));

    let config = Blake3Config::arity2(&PID, &SID, 62, 1);
    let tree = config.tree().unwrap();
    let len = 1usize << 58;
    let o = ark_mc::Opening::<Vec<Digest28>, (), collection28::Layer> {
        values: vec![[0; 28]],
        salts: vec![()],
        coset: (0..62)
            .map(|_| collection28::Layer::Digests(vec![[0; 28]]))
            .collect(),
    };
    assert!(!tree.verify_direct(&vec![[0u8; 28]], len, &[1usize << 57], &o));
}

/// The BLAKE3 limit is exactly 2^56 symbols: a length of 2^56 still passes
/// placement (its largest index, 2^56 - 1, fits in 7 bytes); 2^56 + 1 does not.
#[test]
fn blake3_trees_accept_up_to_2_pow_56_symbols() {
    let config = Blake3Config::arity2(&PID, &SID, 60, 1);
    let tree = config.tree().unwrap();
    assert_eq!(tree.max_message_len() as u64, 1u64 << 56);
    assert!(tree.is_valid_placement(1 << 56));
    assert!(!tree.is_valid_placement((1 << 56) + 1));
    // SHA-256 trees write the index in 8 bytes and keep no extra limit.
    let config = Sha256Config::arity2(&PID, &SID, 60, 1);
    assert_eq!(config.tree().unwrap().max_message_len(), usize::MAX);
}
