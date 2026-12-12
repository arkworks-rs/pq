//! `commit_hiding` on the hiding configurations' trees.
#![allow(clippy::unwrap_used)]

use ark_mc::hashers::blake3_byte_layout::{Blake3BasedConfig, Blake3HidingConfig, Blake3Leaf};
use ark_mc::hashers::sha256_byte_layout::{
    Digest, Sha256BasedConfig, Sha256HidingConfig, Sha256SaltedLeaf,
};
use ark_mc::TreeError;
use core::convert::Infallible;
use rand_core::{TryCryptoRng, TryRng};

const PID: [u8; 32] = [7; 32];
const SID: [u8; 32] = [9; 32];

/// A deterministic test generator (xorshift64*): not cryptographic, marked
/// as such only so the tests can reproduce the salts.
#[derive(Clone)]
struct TestRng(u64);

impl TestRng {
    fn step(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn salts(&mut self, n: usize) -> Vec<[u8; 32]> {
        (0..n)
            .map(|_| {
                let mut salt = [0u8; 32];
                self.try_fill_bytes(&mut salt).unwrap();
                salt
            })
            .collect()
    }
}

impl TryRng for TestRng {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.step() as u32)
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(self.step())
    }
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        for chunk in dst.chunks_mut(8) {
            let bytes = self.step().to_le_bytes();
            chunk.copy_from_slice(&bytes[..chunk.len()]);
        }
        Ok(())
    }
}
impl TryCryptoRng for TestRng {}

#[derive(Debug)]
struct Exhausted;
impl core::fmt::Display for Exhausted {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("entropy source exhausted")
    }
}
impl core::error::Error for Exhausted {}

/// Fails once it has produced `budget` fills; counts every call.
struct FailingRng {
    budget: usize,
    calls: usize,
}
impl TryRng for FailingRng {
    type Error = Exhausted;
    fn try_next_u32(&mut self) -> Result<u32, Exhausted> {
        Err(Exhausted)
    }
    fn try_next_u64(&mut self) -> Result<u64, Exhausted> {
        Err(Exhausted)
    }
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Exhausted> {
        self.calls += 1;
        if self.calls > self.budget {
            return Err(Exhausted);
        }
        dst.fill(0x5a);
        Ok(())
    }
}
impl TryCryptoRng for FailingRng {}

fn symbols<const S: usize>(n: usize) -> Vec<[u8; S]> {
    (0..n).map(|i| [i as u8 ^ 0x3c; S]).collect()
}

#[test]
fn sha256_commit_hiding_equals_commit_based_under_the_same_salts() {
    for (depth, n) in [(1, 1), (3, 5), (4, 16), (5, 23)] {
        let hiding = Sha256HidingConfig::<16, 131>::arity2(&PID, &SID, depth, 1);
        let based = Sha256BasedConfig::<Sha256SaltedLeaf<16, 32, 131>, 16>::arity2(
            &PID,
            &SID,
            depth,
            1,
            Sha256SaltedLeaf,
        );
        let message = symbols::<16>(n);
        let mut rng = TestRng(0x9e37_79b9_7f4a_7c15 ^ n as u64);
        let salts = rng.clone().salts(n);

        let tree = hiding.tree().unwrap();
        let hidden = tree.commit_hiding(&message, &mut rng).unwrap();
        let reference = based
            .tree()
            .unwrap()
            .commit_based::<[u8; 16], Vec<Digest>>(&message, &salts)
            .unwrap();
        assert_eq!(hidden.commitment, reference.commitment);
        assert_eq!(hidden.trapdoor.salts, salts);
        assert_eq!(hidden.trapdoor.layers, reference.trapdoor.layers);

        let q = [0, n - 1];
        let q = &q[..if n > 1 { 2 } else { 1 }];
        let values: Vec<[u8; 16]> = q.iter().map(|&i| message[i]).collect();
        let opening = tree.open_based(&values, &hidden.trapdoor, q).unwrap();
        assert!(tree.verify_based(&hidden.commitment, n, q, &opening));
    }
}

#[test]
fn blake3_commit_hiding_equals_commit_based_under_the_same_salts() {
    for (depth, n) in [(1, 2), (3, 7), (4, 16)] {
        let hiding = Blake3HidingConfig::<28, 128>::arity2(&PID, &SID, depth, 1);
        let based = Blake3BasedConfig::<Blake3Leaf<28, 32, 28, 128>, 28>::arity2(
            &PID,
            &SID,
            depth,
            1,
            Blake3Leaf::default(),
        );
        let message = symbols::<28>(n);
        let mut rng = TestRng(0x1234_5678 ^ n as u64);
        let salts = rng.clone().salts(n);

        let tree = hiding.tree().unwrap();
        let hidden = tree.commit_hiding(&message, &mut rng).unwrap();
        let reference = based
            .tree()
            .unwrap()
            .commit_based::<[u8; 28], Vec<[u8; 28]>>(&message, &salts)
            .unwrap();
        assert_eq!(hidden.commitment, reference.commitment);
        assert_eq!(hidden.trapdoor.salts, salts);
        assert_eq!(hidden.trapdoor.layers, reference.trapdoor.layers);

        let q = [1usize];
        let values = [message[1]];
        let opening = tree.open_based(&values, &hidden.trapdoor, &q).unwrap();
        assert!(tree.verify_based(&hidden.commitment, n, &q, &opening));
    }
}

#[test]
fn a_failing_rng_returns_an_error_and_no_commitment() {
    let config = Sha256HidingConfig::<16, 131>::arity2(&PID, &SID, 4, 1);
    let tree = config.tree().unwrap();
    for budget in [0, 1, 9] {
        let mut rng = FailingRng { budget, calls: 0 };
        let result = tree.commit_hiding(&symbols::<16>(16), &mut rng);
        assert_eq!(result.err(), Some(TreeError::Randomness));
        assert_eq!(rng.calls, budget + 1);
    }
    let config = Blake3HidingConfig::<28, 128>::arity2(&PID, &SID, 4, 1);
    let tree = config.tree().unwrap();
    let mut rng = FailingRng {
        budget: 3,
        calls: 0,
    };
    let result = tree.commit_hiding(&symbols::<28>(10), &mut rng);
    assert_eq!(result.err(), Some(TreeError::Randomness));
}

#[test]
fn invalid_lengths_are_refused_before_sampling() {
    let config = Sha256HidingConfig::<16, 131>::arity2(&PID, &SID, 3, 1);
    let tree = config.tree().unwrap();
    for n in [0, 9, 1000] {
        let mut rng = FailingRng {
            budget: usize::MAX,
            calls: 0,
        };
        let result = tree.commit_hiding(&symbols::<16>(n), &mut rng);
        assert_eq!(result.err(), Some(TreeError::InvalidPlacement));
        assert_eq!(rng.calls, 0);
    }
}

#[test]
fn the_hiding_config_is_the_based_config_with_32_byte_salts() {
    // The hiding configuration is the based one with `Sha256SaltedLeaf<_, 32, _>`:
    // the same bytes for the same salts.
    let hiding = Sha256HidingConfig::<32, 147>::arity8(&PID, &SID, 2, 2);
    let based = Sha256BasedConfig::<Sha256SaltedLeaf<32, 32, 147>, 32>::arity8(
        &PID,
        &SID,
        2,
        2,
        Sha256SaltedLeaf,
    );
    let message = symbols::<32>(100);
    let salts = TestRng(5).salts(100);
    let a = hiding
        .tree()
        .unwrap()
        .commit_based::<[u8; 32], Vec<Digest>>(&message, &salts)
        .unwrap();
    let b = based
        .tree()
        .unwrap()
        .commit_based::<[u8; 32], Vec<Digest>>(&message, &salts)
        .unwrap();
    assert_eq!(a.commitment, b.commitment);
}
