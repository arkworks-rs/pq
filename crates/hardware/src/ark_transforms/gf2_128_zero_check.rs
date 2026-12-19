//! Kernels of a zero-check prover over GF(2^128): binding packed bits by
//! weights, the sums of an eq-factored round, and the products of a window
//! of rounds.
//!
//! The field and the element representation are those of
//! [`gf2_128`](super::gf2_128): polynomials over GF(2) modulo
//! x^128 + x^7 + x^2 + x + 1, an element being a `u128` whose bit `i` is the
//! coefficient of x^i. Addition is XOR.
//!
//! Every kernel exists twice, and both return the same values:
//!
//! - in [`portable`], plain Rust for every target;
//! - as a method of [`Kernels`], x86-64 with AVX-512 (F, BW, VBMI), GFNI and
//!   VPCLMULQDQ. [`Kernels::detect`] returns `None` on a CPU without them.
//!
//! The free functions of this module ([`fold_low_bits`], [`fold_high_bits`],
//! [`fold_high_bits_planes`], [`to_planes`], [`from_planes`],
//! [`eq_round_pass`], [`eq_round_into`], [`fold_values`],
//! [`window_products`], [`store_values`]) take the second where the CPU has it and the first
//! otherwise.
//!
//! A packed bit table is a slice of `u64` words, entry `i` being bit
//! `i % 64` of word `i / 64`. Every kernel works on the slices it is given; splitting a pass
//! over threads is the caller's job. Sums in the field are exact, so a pass
//! split into chunks and merged in any order gives the same bits.

/// x^128 modulo the field polynomial: x^7 + x^2 + x + 1.
const FOLD: u64 = 0x87;

/// The CPU kernels: proof that the CPU has the instructions.
#[derive(Clone, Copy, Debug)]
pub struct Kernels(());

impl Kernels {
    /// `None` if the CPU lacks AVX-512F, AVX-512BW, AVX-512VBMI, GFNI or
    /// VPCLMULQDQ, or if they were not enabled at compile time and the `std`
    /// feature (run-time detection) is off.
    #[inline]
    pub fn detect() -> Option<Self> {
        #[cfg(target_arch = "x86_64")]
        if backend::available() {
            return Some(Self(()));
        }
        None
    }

    /// [`portable::fold_low_bits`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::fold_low_bits`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn fold_low_bits(self, words: &[u64], k: u32, weights: &[u128], out: &mut [u128]) {
        check_fold_low(words, k, weights, out);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: a `Kernels` exists only if `available` returned true, so
        // the CPU has the features the backend is compiled for.
        unsafe {
            backend::fold_low_bits(words, k, weights, out);
        }
    }

    /// [`portable::fold_high_bits`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::fold_high_bits`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn fold_high_bits(self, rows: &[u64], cols_log: u32, weights: &[u128], out: &mut [u128]) {
        check_fold_high(rows, cols_log, weights, out);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::fold_high_bits(rows, cols_log, weights, out);
        }
    }

    /// [`portable::fold_high_bits_planes`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::fold_high_bits_planes`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn fold_high_bits_planes(
        self,
        rows: &[u64],
        cols_log: u32,
        weights: &[u128],
        planes: &mut [u128],
    ) {
        check_fold_high(rows, cols_log, weights, planes);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::fold_high_bits_planes(rows, cols_log, weights, planes);
        }
    }

    /// [`portable::to_planes`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::to_planes`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn to_planes(self, x: &mut [u128]) {
        check_planes(x);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::to_planes(x);
        }
    }

    /// [`portable::from_planes`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::from_planes`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn from_planes(self, x: &mut [u128]) {
        check_planes(x);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::from_planes(x);
        }
    }

    /// [`portable::eq_round_pass`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::eq_round_pass`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn eq_round_pass(
        self,
        a: &mut [u128],
        b: &mut [u128],
        e: &[u128],
        r: Option<u128>,
    ) -> (u128, u128) {
        check_eq_round(a, b, e, r);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::eq_round_pass(a, b, e, r)
        }
        // A `Kernels` exists only on x86-64.
        #[cfg(not(target_arch = "x86_64"))]
        portable::eq_round_pass(a, b, e, r)
    }

    /// [`portable::eq_round_into`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::eq_round_into`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn eq_round_into(
        self,
        a: &[u128],
        b: &[u128],
        e: &[u128],
        r: u128,
        out_a: &mut [u128],
        out_b: &mut [u128],
    ) -> (u128, u128) {
        check_eq_into(a, b, e, out_a, out_b);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::eq_round_into(a, b, e, r, out_a, out_b)
        }
        // A `Kernels` exists only on x86-64.
        #[cfg(not(target_arch = "x86_64"))]
        portable::eq_round_into(a, b, e, r, out_a, out_b)
    }

    /// [`portable::fold_values`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::fold_values`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn fold_values(self, src: &[u128], k: u32, weights: &[u128], out: &mut [u128]) {
        check_fold_values(src, k, weights, out);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::fold_values(src, k, weights, out);
        }
    }

    /// [`portable::window_products`] on the CPU kernels.
    ///
    /// # Panics
    /// As [`portable::window_products`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn window_products(self, w: u32, u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
        check_window(w, u, v, e, acc);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::window_products(w, u, v, e, acc);
        }
    }

    /// [`portable::store_values`] on the CPU kernels: the whole lines of
    /// `dst` are written with non-temporal stores (past the caches, without
    /// reading them first), then a store fence.
    ///
    /// # Panics
    /// As [`portable::store_values`].
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn store_values(self, src: &[u128], dst: &mut [u128]) {
        check_store(src, dst);
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `fold_low_bits`.
        unsafe {
            backend::store_values(src, dst);
        }
    }
}

/// [`portable::fold_low_bits`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::fold_low_bits`].
#[inline]
pub fn fold_low_bits(words: &[u64], k: u32, weights: &[u128], out: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.fold_low_bits(words, k, weights, out),
        None => portable::fold_low_bits(words, k, weights, out),
    }
}

/// [`portable::fold_high_bits`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::fold_high_bits`].
#[inline]
pub fn fold_high_bits(rows: &[u64], cols_log: u32, weights: &[u128], out: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.fold_high_bits(rows, cols_log, weights, out),
        None => portable::fold_high_bits(rows, cols_log, weights, out),
    }
}

/// [`portable::fold_high_bits_planes`], on the CPU kernels where the CPU has
/// them.
///
/// # Panics
/// As [`portable::fold_high_bits_planes`].
#[inline]
pub fn fold_high_bits_planes(rows: &[u64], cols_log: u32, weights: &[u128], planes: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.fold_high_bits_planes(rows, cols_log, weights, planes),
        None => portable::fold_high_bits_planes(rows, cols_log, weights, planes),
    }
}

/// [`portable::to_planes`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::to_planes`].
#[inline]
pub fn to_planes(x: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.to_planes(x),
        None => portable::to_planes(x),
    }
}

/// [`portable::from_planes`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::from_planes`].
#[inline]
pub fn from_planes(x: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.from_planes(x),
        None => portable::from_planes(x),
    }
}

/// [`portable::eq_round_pass`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::eq_round_pass`].
#[inline]
pub fn eq_round_pass(a: &mut [u128], b: &mut [u128], e: &[u128], r: Option<u128>) -> (u128, u128) {
    match Kernels::detect() {
        Some(cpu) => cpu.eq_round_pass(a, b, e, r),
        None => portable::eq_round_pass(a, b, e, r),
    }
}

/// [`portable::eq_round_into`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::eq_round_into`].
#[inline]
pub fn eq_round_into(
    a: &[u128],
    b: &[u128],
    e: &[u128],
    r: u128,
    out_a: &mut [u128],
    out_b: &mut [u128],
) -> (u128, u128) {
    match Kernels::detect() {
        Some(cpu) => cpu.eq_round_into(a, b, e, r, out_a, out_b),
        None => portable::eq_round_into(a, b, e, r, out_a, out_b),
    }
}

/// [`portable::fold_values`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::fold_values`].
#[inline]
pub fn fold_values(src: &[u128], k: u32, weights: &[u128], out: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.fold_values(src, k, weights, out),
        None => portable::fold_values(src, k, weights, out),
    }
}

/// [`portable::window_products`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::window_products`].
#[inline]
pub fn window_products(w: u32, u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.window_products(w, u, v, e, acc),
        None => portable::window_products(w, u, v, e, acc),
    }
}

/// [`portable::store_values`], on the CPU kernels where the CPU has them.
///
/// # Panics
/// As [`portable::store_values`].
#[inline]
pub fn store_values(src: &[u128], dst: &mut [u128]) {
    match Kernels::detect() {
        Some(cpu) => cpu.store_values(src, dst),
        None => portable::store_values(src, dst),
    }
}

// The shape checks, shared by both implementations so that both panic on
// the same inputs.

/// Adds the 27 three-variable window products of two packed word streams
/// after binding each word's bits with the same 64 weights.
///
/// # Panics
/// Each stream must hold eight words per suffix weight, the low weights
/// must have length 64, and the accumulator must have 27 entries.
pub fn weighted_word_products(
    a: &[u64],
    b: &[u64],
    weights: &[u128],
    e: &[u128],
    acc: &mut [u128],
) {
    assert_eq!(weights.len(), 64);
    assert_eq!(Some(a.len()), e.len().checked_mul(8));
    assert_eq!(a.len(), b.len());
    assert_eq!(acc.len(), 27);
    #[cfg(target_arch = "x86_64")]
    let (a, b, e) = if backend::available() {
        let n = e.len() & !3;
        // SAFETY: detection checked every target feature and the lengths
        // above cover all four-suffix groups.
        unsafe { backend::fused(&a[..8 * n], &b[..8 * n], weights, &e[..n], acc) };
        (&a[8 * n..], &b[8 * n..], &e[n..])
    } else {
        (a, b, e)
    };
    for ((a, b), eq) in a.as_chunks::<8>().0.iter().zip(b.as_chunks::<8>().0).zip(e) {
        let (mut u, mut v) = ([0; 8], [0; 8]);
        portable::fold_low_bits(a, 6, weights, &mut u);
        portable::fold_low_bits(b, 6, weights, &mut v);
        portable::window_products(3, &u, &v, core::slice::from_ref(eq), acc);
    }
}

/// The most suffix weights of the two middle factors that the CPU kernel of
/// [`word_window3`] prepares matrices for.
pub const WORD_WINDOW_FACTORS: (usize, usize) = (16, 64);

/// Adds the 27 three-variable window products of two packed word streams
/// over several blocks, the suffix weight given in factors.
///
/// A suffix is eight words of each stream. Each word's bits are bound with
/// the 64 `weights`; the eight values of a suffix are the corners of the
/// window. Suffix `s` of block `h` has the weight
/// `e_hi[h] · e_slot[s mod 8] · e_a[(s / 8) mod n_a] · e_b[s / (8 n_a)]`,
/// with `n_a = e_a.len()`; a block is `8 · e_a.len() · e_b.len()` suffixes.
/// `acc[z]` gains the weighted sum of the products at grid point `z`, as in
/// [`window_products`].
///
/// The CPU kernel folds the weights `e_a` into the matrices that bind `a`'s
/// bits and `e_b` into `b`'s, so no value is multiplied by its weight; the
/// eight `e_slot` weights and `e_hi` multiply the sums of a block once.
///
/// # Panics
/// `weights` must have length 64, `e_slot` length 8, `acc` length 27, and
/// each stream `64 · e_a.len() · e_b.len() · e_hi.len()` words.
#[allow(clippy::too_many_arguments)]
pub fn word_window3(
    a: &[u64],
    b: &[u64],
    weights: &[u128],
    e_slot: &[u128],
    e_a: &[u128],
    e_b: &[u128],
    e_hi: &[u128],
    acc: &mut [u128],
) {
    assert_eq!(weights.len(), 64);
    assert_eq!(e_slot.len(), 8);
    assert_eq!(acc.len(), 27);
    let tiles = e_a.len().checked_mul(e_b.len()).expect("block size");
    let words = tiles
        .checked_mul(64)
        .and_then(|n| n.checked_mul(e_hi.len()))
        .expect("stream size");
    assert_eq!(a.len(), words);
    assert_eq!(b.len(), words);
    #[cfg(target_arch = "x86_64")]
    if backend::available()
        && e_a.len() <= WORD_WINDOW_FACTORS.0
        && e_b.len() <= WORD_WINDOW_FACTORS.1
        && tiles > 0
    {
        // SAFETY: detection checked every target feature; the lengths above
        // cover every tile of every block.
        unsafe { backend::words3(a, b, weights, e_slot, e_a, e_b, e_hi, acc) };
        return;
    }
    portable::word_window3(a, b, weights, e_slot, e_a, e_b, e_hi, acc);
}

/// [`word_window3`] for the pass that binds nine bits per entry and keeps
/// the bound tables: entry `x` of a stream is its words `8 x .. 8 x + 8`,
/// bit `j` of word `8 x + p` weighted by `weights[j] · prefix[p]`. The
/// entries are written to `out_a` and `out_b`; a suffix is eight entries,
/// the corners of the window, weighted as in [`word_window3`].
///
/// # Panics
/// `weights` must have length 64, `prefix` and `e_slot` length 8, `acc`
/// length 27, each stream `512 · e_a.len() · e_b.len() · e_hi.len()` words
/// and each output an eighth of that.
#[allow(clippy::too_many_arguments)]
pub fn word_window3_store(
    a: &[u64],
    b: &[u64],
    weights: &[u128],
    prefix: &[u128],
    e_slot: &[u128],
    e_a: &[u128],
    e_b: &[u128],
    e_hi: &[u128],
    acc: &mut [u128],
    out_a: &mut [u128],
    out_b: &mut [u128],
) {
    assert_eq!(weights.len(), 64);
    assert_eq!(prefix.len(), 8);
    assert_eq!(e_slot.len(), 8);
    assert_eq!(acc.len(), 27);
    let tiles = e_a.len().checked_mul(e_b.len()).expect("block size");
    let entries = tiles
        .checked_mul(64)
        .and_then(|n| n.checked_mul(e_hi.len()))
        .expect("stream size");
    assert_eq!(Some(a.len()), entries.checked_mul(8));
    assert_eq!(a.len(), b.len());
    assert_eq!(out_a.len(), entries);
    assert_eq!(out_b.len(), entries);
    #[cfg(target_arch = "x86_64")]
    if backend::available()
        && e_a.len() <= WORD_WINDOW_FACTORS.0
        && e_b.len() <= WORD_WINDOW_FACTORS.1
        && tiles > 0
    {
        // SAFETY: detection checked every target feature; the lengths above
        // cover every tile of every block and its entries.
        unsafe {
            backend::words3_store(
                a, b, weights, prefix, e_slot, e_a, e_b, e_hi, acc, out_a, out_b,
            )
        };
        return;
    }
    portable::word_window3_store(
        a, b, weights, prefix, e_slot, e_a, e_b, e_hi, acc, out_a, out_b,
    );
}

fn check_store(src: &[u128], dst: &[u128]) {
    assert_eq!(src.len(), dst.len(), "src and dst differ in length");
}

fn check_fold_low(words: &[u64], k: u32, weights: &[u128], out: &[u128]) {
    assert!((6..=10).contains(&k), "k = {k} is outside 6..=10");
    assert_eq!(weights.len(), 1 << k, "weights.len() != 2^k");
    assert_eq!(
        Some(words.len()),
        out.len().checked_mul(1 << (k - 6)),
        "words.len() != out.len() * 2^(k - 6)"
    );
}

fn check_fold_high(rows: &[u64], cols_log: u32, weights: &[u128], out: &[u128]) {
    assert!(
        (7..usize::BITS - 1).contains(&cols_log),
        "cols_log = {cols_log} is below 7 or too large"
    );
    assert_eq!(out.len(), 1 << cols_log, "out.len() != 2^cols_log");
    assert_eq!(
        Some(rows.len()),
        weights.len().checked_mul(1 << (cols_log - 6)),
        "rows.len() != weights.len() * 2^(cols_log - 6)"
    );
}

fn check_planes(x: &[u128]) {
    assert!(
        x.len().is_multiple_of(64),
        "x.len() is not a multiple of 64"
    );
}

fn check_eq_round(a: &[u128], b: &[u128], e: &[u128], r: Option<u128>) {
    assert_eq!(a.len(), b.len(), "a and b differ in length");
    let pairs = match r {
        Some(_) => {
            assert!(a.len().is_multiple_of(2), "a folded table has odd length");
            a.len() / 2
        }
        None => a.len(),
    };
    assert_eq!(Some(pairs), e.len().checked_mul(2), "e.len() != pairs");
}

fn check_eq_into(a: &[u128], b: &[u128], e: &[u128], out_a: &[u128], out_b: &[u128]) {
    assert_eq!(a.len(), b.len(), "a and b differ in length");
    assert_eq!(
        Some(a.len()),
        e.len().checked_mul(4),
        "a.len() != 4 e.len()"
    );
    assert_eq!(out_a.len(), 2 * e.len(), "out_a.len() != 2 e.len()");
    assert_eq!(out_b.len(), 2 * e.len(), "out_b.len() != 2 e.len()");
}

fn check_fold_values(src: &[u128], k: u32, weights: &[u128], out: &[u128]) {
    assert!((2..=6).contains(&k), "k = {k} is outside 2..=6");
    assert_eq!(weights.len(), 1 << k, "weights.len() != 2^k");
    assert!(
        src.len() <= out.len().saturating_mul(1 << k),
        "src.len() > out.len() * 2^k"
    );
}

fn check_window(w: u32, u: &[u128], v: &[u128], e: &[u128], acc: &[u128]) {
    assert!((1..=3).contains(&w), "w = {w} is outside 1..=3");
    assert_eq!(u.len(), v.len(), "u and v differ in length");
    assert_eq!(
        Some(u.len()),
        e.len().checked_mul(1 << w),
        "u.len() != e.len() * 2^w"
    );
    assert_eq!(acc.len(), 3usize.pow(w), "acc.len() != 3^w");
}

/// `a * b` for two polynomials of degree below 64: four bits of `b` at a
/// time, from the sixteen multiples of `a`.
const fn clmul64(a: u64, b: u64) -> u128 {
    let mut multiples = [0u128; 16];
    let mut i = 1;
    while i < 16 {
        multiples[i] = if i % 2 == 1 {
            multiples[i - 1] ^ a as u128
        } else {
            multiples[i / 2] << 1
        };
        i += 1;
    }
    let (mut acc, mut shift) = (0u128, 64);
    while shift > 0 {
        shift -= 4;
        acc = (acc << 4) ^ multiples[((b >> shift) & 15) as usize];
    }
    acc
}

/// `lo + mid * x^64 + hi * x^128`, reduced.
const fn reduce3(lo: u128, mid: u128, hi: u128) -> u128 {
    // hi * x^128 = (hi mod x^64) * x^128 + (hi div x^64) * x^192, and
    // x^192 = x^64 * x^128 = x^64 * FOLD: both move into `mid`.
    let mid = mid ^ clmul64((hi >> 64) as u64, FOLD) ^ (hi << 64);
    lo ^ (mid << 64) ^ clmul64((mid >> 64) as u64, FOLD)
}

/// The product in the field.
const fn mul(a: u128, b: u128) -> u128 {
    let (a0, a1, b0, b1) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
    reduce3(
        clmul64(a0, b0),
        clmul64(a0, b1) ^ clmul64(a1, b0),
        clmul64(a1, b1),
    )
}

/// The transpose of an 8 x 8 bit matrix whose row `r` is byte `r` and whose
/// column `c` is bit `c` of each byte.
const fn transpose8(mut x: u64) -> u64 {
    // Swap the off-diagonal halves of each 2 x 2, then 4 x 4, then 8 x 8
    // block. Bit (r, c) is bit 8 r + c.
    let t = (x ^ (x >> 7)) & 0x00aa_00aa_00aa_00aa;
    x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_cccc_0000_cccc;
    x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_f0f0_f0f0;
    x ^ t ^ (t << 28)
}

/// The GFNI matrix (the second operand of `vgf2p8affineqb`) that maps a
/// byte whose bit `c` selects `weights[c]` to byte `o` of the sum of the
/// selected weights. Missing weights (`weights.len() < 8`) are zero.
///
/// The instruction sets bit `j` of its result to the parity of
/// `byte(7 - j) & input`, so byte `7 - j` of the matrix holds, in bit `c`,
/// bit `8 o + j` of `weights[c]`.
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
fn matrix(weights: &[u128], o: usize) -> u64 {
    let mut rows = 0u64;
    for (c, w) in weights.iter().take(8).enumerate() {
        rows |= (((w >> (8 * o)) & 0xff) as u64) << (8 * c);
    }
    // After the transpose byte `j` holds the bits `8 o + j`; the
    // instruction reads its rows from the top byte down.
    transpose8(rows).swap_bytes()
}

/// Values on {0, 1}^w (index bit `i` is coordinate `i`) to values on
/// {0, 1, inf}^w (index `sum d_i 3^i`, digit 2 for inf), where the value at
/// inf in a coordinate is the sum of the values at 0 and 1 (the leading
/// coefficient of a multilinear function, in characteristic 2).
///
/// `values` holds the 2^w inputs first and the 3^w outputs after the call.
#[inline(always)]
fn extend<T: Copy>(w: usize, values: &mut [T; 27], add: impl Fn(T, T) -> T) {
    let mut other = *values;
    let (mut src, mut dst) = (values, &mut other);
    let mut p3 = 1;
    for i in 0..w {
        // Coordinates below `i` are in base 3, from `i` on in base 2.
        for high in 0..1usize << (w - i - 1) {
            for low in 0..p3 {
                let v0 = src[low + p3 * 2 * high];
                let v1 = src[low + p3 * (2 * high + 1)];
                dst[low + p3 * 3 * high] = v0;
                dst[low + p3 * (3 * high + 1)] = v1;
                dst[low + p3 * (3 * high + 2)] = add(v0, v1);
            }
        }
        core::mem::swap(&mut src, &mut dst);
        p3 *= 3;
    }
    if w % 2 == 1 {
        // The result is in `other`.
        *dst = *src;
    }
}

/// The kernels in plain Rust, for every target. They define the results;
/// the CPU kernels return the same.
pub mod portable {
    use super::{
        check_eq_into, check_eq_round, check_fold_high, check_fold_low, check_fold_values,
        check_planes, check_store, check_window, extend, mul, transpose8,
    };

    /// The 256 sums of the subsets of eight weights: entry `s` is the sum of
    /// `weights[c]` over the bits `c` set in `s`. Missing weights are zero.
    fn subset_sums(weights: &[u128], table: &mut [u128; 256]) {
        table[0] = 0;
        for s in 1..256usize {
            let low = s.trailing_zeros() as usize;
            let w = weights.get(low).copied().unwrap_or(0);
            table[s] = table[s & (s - 1)] ^ w;
        }
    }

    /// Binds the `k` lowest variables of a packed bit table by weights:
    /// `out[j] = sum over c < 2^k of weights[c] * bit c of window j`, where
    /// window `j` is the 2^k bits `j * 2^k ..` of `words` (2^(k - 6) words).
    /// `out` is overwritten.
    ///
    /// # Panics
    /// If `k` is outside 6..=10, `weights.len() != 2^k`, or
    /// `words.len() != out.len() * 2^(k - 6)`.
    pub fn fold_low_bits(words: &[u64], k: u32, weights: &[u128], out: &mut [u128]) {
        check_fold_low(words, k, weights, out);
        let per_window = 1usize << (k - 6);
        let bytes = 8 * per_window;
        out.fill(0);
        // Sixteen byte positions at a time: 64 KiB of tables.
        let mut tables = [[0u128; 256]; 16];
        for first in (0..bytes).step_by(16) {
            let count = (bytes - first).min(16);
            for (p, table) in tables.iter_mut().take(count).enumerate() {
                subset_sums(&weights[8 * (first + p)..], table);
            }
            for (o, window) in out.iter_mut().zip(words.chunks_exact(per_window)) {
                let mut acc = 0;
                for (p, table) in tables.iter().take(count).enumerate() {
                    let q = first + p;
                    acc ^= table[((window[q / 8] >> (8 * (q % 8))) & 0xff) as usize];
                }
                *o ^= acc;
            }
        }
    }

    /// Binds the high variables of a packed bit table by weights:
    /// `out[col] += sum over rows of weights[row] * bit(row, col)`, where the
    /// table is `weights.len()` rows of 2^cols_log bits each, row `row` being
    /// the 2^(cols_log - 6) words `rows[row * 2^(cols_log - 6) ..]` (bit `col`
    /// of a row is bit `col % 64` of its word `col / 64`).
    ///
    /// Groups of eight rows: one 256-entry subset-sum table per group, one
    /// lookup per column and group.
    ///
    /// # Panics
    /// If `cols_log < 7` or `cols_log` is too large to shift,
    /// `out.len() != 2^cols_log`, or
    /// `rows.len() != weights.len() * 2^(cols_log - 6)`.
    pub fn fold_high_bits(rows: &[u64], cols_log: u32, weights: &[u128], out: &mut [u128]) {
        check_fold_high(rows, cols_log, weights, out);
        let per_row = 1usize << (cols_log - 6);
        let mut table = [0u128; 256];
        for (group, w) in weights.chunks(8).enumerate() {
            subset_sums(w, &mut table);
            let first = 8 * group * per_row;
            for t in 0..per_row {
                for shift in (0..64).step_by(8) {
                    // Byte `r` holds the eight bits of row `r` at this byte
                    // position; after the transpose byte `c` holds the bits
                    // of column `c` (bit `r` from row `r`).
                    let mut bytes = 0u64;
                    for r in 0..w.len() {
                        let byte = (rows[first + r * per_row + t] >> shift) as u8;
                        bytes |= (byte as u64) << (8 * r);
                    }
                    let columns = transpose8(bytes);
                    let col = 64 * t + shift;
                    for (c, o) in out[col..col + 8].iter_mut().enumerate() {
                        *o ^= table[((columns >> (8 * c)) & 0xff) as usize];
                    }
                }
            }
        }
    }

    /// [`fold_high_bits`] with the sums in the plane layout of
    /// [`to_planes`]: `planes` holds `to_planes(out)` before and after the
    /// call. Sums of several calls (over different rows) can be added in
    /// this layout and converted once with [`from_planes`].
    ///
    /// # Panics
    /// As [`fold_high_bits`], with `planes` for `out`.
    pub fn fold_high_bits_planes(
        rows: &[u64],
        cols_log: u32,
        weights: &[u128],
        planes: &mut [u128],
    ) {
        check_fold_high(rows, cols_log, weights, planes);
        from_planes(planes);
        fold_high_bits(rows, cols_log, weights, planes);
        to_planes(planes);
    }

    /// Each tile of 64 elements to sixteen byte planes: byte `o` of element
    /// `c` of a tile moves to byte `64 o + c` of the tile (its 1024 bytes,
    /// element `c` being bytes `16 c ..`, least significant first).
    ///
    /// # Panics
    /// If `x.len()` is not a multiple of 64.
    pub fn to_planes(x: &mut [u128]) {
        check_planes(x);
        for tile in x.as_chunks_mut::<64>().0 {
            let mut bytes = [0u8; 1024];
            for (c, e) in tile.iter().enumerate() {
                for (o, b) in e.to_le_bytes().into_iter().enumerate() {
                    bytes[64 * o + c] = b;
                }
            }
            for (e, b) in tile.iter_mut().zip(bytes.as_chunks::<16>().0) {
                *e = u128::from_le_bytes(*b);
            }
        }
    }

    /// The inverse of [`to_planes`].
    ///
    /// # Panics
    /// If `x.len()` is not a multiple of 64.
    pub fn from_planes(x: &mut [u128]) {
        check_planes(x);
        for tile in x.as_chunks_mut::<64>().0 {
            let mut bytes = [0u8; 1024];
            for (e, b) in tile.iter().zip(bytes.as_chunks_mut::<16>().0) {
                *b = e.to_le_bytes();
            }
            for (c, e) in tile.iter_mut().enumerate() {
                let le: [u8; 16] = core::array::from_fn(|o| bytes[64 * o + c]);
                *e = u128::from_le_bytes(le);
            }
        }
    }

    /// One pass of an eq-factored round over two tables of pairs.
    ///
    /// If `r` is `Some`, first binds the lowest variable of both tables by
    /// `r`: `a[k] = a[2k] + r * (a[2k + 1] + a[2k])` for `k < a.len() / 2`,
    /// the same for `b`; the upper halves are left as they were. Then, over
    /// the pairs `(a[2k], a[2k + 1])` of the (new) tables, returns
    ///
    /// - `G1 = sum over k of e[k] * a[2k + 1] * b[2k + 1]`,
    /// - `Ginf = sum over k of e[k] * (a[2k] + a[2k + 1]) * (b[2k] + b[2k + 1])`.
    ///
    /// # Panics
    /// If `a` and `b` differ in length, `r` is `Some` and the length is odd,
    /// or the number of pairs is not `e.len()`.
    pub fn eq_round_pass(
        a: &mut [u128],
        b: &mut [u128],
        e: &[u128],
        r: Option<u128>,
    ) -> (u128, u128) {
        check_eq_round(a, b, e, r);
        if let Some(r) = r {
            for k in 0..a.len() / 2 {
                a[k] = a[2 * k] ^ mul(r, a[2 * k] ^ a[2 * k + 1]);
                b[k] = b[2 * k] ^ mul(r, b[2 * k] ^ b[2 * k + 1]);
            }
        }
        let (mut g1, mut ginf) = (0, 0);
        for (k, &e) in e.iter().enumerate() {
            let (a0, a1, b0, b1) = (a[2 * k], a[2 * k + 1], b[2 * k], b[2 * k + 1]);
            g1 ^= mul(e, mul(a1, b1));
            ginf ^= mul(e, mul(a0 ^ a1, b0 ^ b1));
        }
        (g1, ginf)
    }

    /// [`eq_round_pass`] with a binding, out of place: binds the lowest
    /// variable of `a` and `b` (`4 e.len()` entries each) by `r` into
    /// `out_a`, `out_b` (`2 e.len()` entries each),
    /// `out_a[k] = a[2k] + r * (a[2k + 1] + a[2k])`, and returns `G1` and
    /// `Ginf` over the pairs of the outputs. `a` and `b` are not changed, so
    /// a pass split into chunks needs no compaction.
    ///
    /// # Panics
    /// If `a` and `b` differ in length, `a.len() != 4 e.len()`, or an
    /// output does not hold `2 e.len()` entries.
    pub fn eq_round_into(
        a: &[u128],
        b: &[u128],
        e: &[u128],
        r: u128,
        out_a: &mut [u128],
        out_b: &mut [u128],
    ) -> (u128, u128) {
        check_eq_into(a, b, e, out_a, out_b);
        for k in 0..out_a.len() {
            out_a[k] = a[2 * k] ^ mul(r, a[2 * k] ^ a[2 * k + 1]);
            out_b[k] = b[2 * k] ^ mul(r, b[2 * k] ^ b[2 * k + 1]);
        }
        let (mut g1, mut ginf) = (0, 0);
        for (k, &e) in e.iter().enumerate() {
            let (a0, a1) = (out_a[2 * k], out_a[2 * k + 1]);
            let (b0, b1) = (out_b[2 * k], out_b[2 * k + 1]);
            g1 ^= mul(e, mul(a1, b1));
            ginf ^= mul(e, mul(a0 ^ a1, b0 ^ b1));
        }
        (g1, ginf)
    }

    /// The products of a window of `w` rounds (1 <= w <= 3) of two tables.
    ///
    /// `out[j] = sum over c < 2^k of weights[c] * src[j * 2^k + c]`: binds the
    /// `k` lowest variables of a field table. Entries past the end of `src`
    /// are zero.
    ///
    /// # Panics
    /// If `k` is outside 2..=6, `weights.len() != 2^k`, or
    /// `src.len() > out.len() * 2^k`.
    pub fn fold_values(src: &[u128], k: u32, weights: &[u128], out: &mut [u128]) {
        check_fold_values(src, k, weights, out);
        let per = 1usize << k;
        for (j, o) in out.iter_mut().enumerate() {
            let mut acc = 0;
            for (c, &w) in weights.iter().enumerate() {
                if let Some(&x) = src.get(j * per + c) {
                    acc ^= mul(w, x);
                }
            }
            *o = acc;
        }
    }

    /// `dst = src`: the copy of a table that a pass stores.
    ///
    /// # Panics
    /// If `src` and `dst` differ in length.
    pub fn store_values(src: &[u128], dst: &mut [u128]) {
        check_store(src, dst);
        dst.copy_from_slice(src);
    }

    /// Suffix `s` has the 2^w values `u[s * 2^w + x]` and `v[s * 2^w + x]`,
    /// bit `i` of `x` being coordinate `i`. Each is extended to the 3^w
    /// points of {0, 1, inf}^w (index `sum d_i 3^i`, digit 2 for inf, the
    /// value at inf in a coordinate being the sum of the values at 0 and 1:
    /// the leading coefficient), and
    /// `acc[z] += sum over s of e[s] * U_s(z) * V_s(z)`.
    ///
    /// # Panics
    /// If `w` is outside 1..=3, `u` and `v` differ in length,
    /// `u.len() != e.len() * 2^w`, or `acc.len() != 3^w`.
    pub fn window_products(w: u32, u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
        check_window(w, u, v, e, acc);
        let (w, n2) = (w as usize, 1usize << w);
        for (s, &e) in e.iter().enumerate() {
            let (mut eu, mut vv) = ([0u128; 27], [0u128; 27]);
            for x in 0..n2 {
                // e * U is the extension of e * u: multiply before extending.
                eu[x] = mul(e, u[s * n2 + x]);
                vv[x] = v[s * n2 + x];
            }
            extend(w, &mut eu, |x, y| x ^ y);
            extend(w, &mut vv, |x, y| x ^ y);
            for (z, acc) in acc.iter_mut().enumerate() {
                *acc ^= mul(eu[z], vv[z]);
            }
        }
    }
    /// See [`word_window3`](super::word_window3).
    #[allow(clippy::too_many_arguments)]
    pub fn word_window3(
        a: &[u64],
        b: &[u64],
        weights: &[u128],
        e_slot: &[u128],
        e_a: &[u128],
        e_b: &[u128],
        e_hi: &[u128],
        acc: &mut [u128],
    ) {
        let block = 8 * e_a.len() * e_b.len();
        let suffixes = a.as_chunks::<8>().0.iter().zip(b.as_chunks::<8>().0);
        for (i, (a, b)) in suffixes.enumerate() {
            let (h, s) = (i / block, i % block);
            let tile = s / 8;
            let e = mul(
                mul(e_hi[h], e_slot[s % 8]),
                mul(e_a[tile % e_a.len()], e_b[tile / e_a.len()]),
            );
            let (mut u, mut v) = ([0; 8], [0; 8]);
            fold_low_bits(a, 6, weights, &mut u);
            fold_low_bits(b, 6, weights, &mut v);
            window_products(3, &u, &v, core::slice::from_ref(&e), acc);
        }
    }
    /// Reference for [`super::word_window3_store`].
    #[allow(clippy::too_many_arguments)]
    pub fn word_window3_store(
        a: &[u64],
        b: &[u64],
        weights: &[u128],
        prefix: &[u128],
        e_slot: &[u128],
        e_a: &[u128],
        e_b: &[u128],
        e_hi: &[u128],
        acc: &mut [u128],
        out_a: &mut [u128],
        out_b: &mut [u128],
    ) {
        let mut w = [0u128; 512];
        for (p, &d) in prefix.iter().enumerate() {
            for (j, &l) in weights.iter().enumerate() {
                w[64 * p + j] = mul(l, d);
            }
        }
        let block = 8 * e_a.len() * e_b.len();
        let suffixes = a.as_chunks::<64>().0.iter().zip(b.as_chunks::<64>().0);
        let outs = out_a
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(out_b.as_chunks_mut::<8>().0);
        for (i, ((a, b), (u, v))) in suffixes.zip(outs).enumerate() {
            let (h, s) = (i / block, i % block);
            let tile = s / 8;
            let e = mul(
                mul(e_hi[h], e_slot[s % 8]),
                mul(e_a[tile % e_a.len()], e_b[tile / e_a.len()]),
            );
            fold_low_bits(a, 9, &w, u);
            fold_low_bits(b, 9, &w, v);
            window_products(3, u, v, core::slice::from_ref(&e), acc);
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod backend {
    use core::arch::x86_64::{
        __m512i, _mm512_clmulepi64_epi128, _mm512_gf2p8affine_epi64_epi8, _mm512_loadu_si512,
        _mm512_maskz_loadu_epi64, _mm512_maskz_unpacklo_epi64, _mm512_permutex2var_epi64,
        _mm512_permutex2var_epi8, _mm512_permutexvar_epi8, _mm512_set1_epi64, _mm512_set_epi64,
        _mm512_setzero_si512, _mm512_shuffle_i64x2, _mm512_storeu_si512, _mm512_stream_si512,
        _mm512_ternarylogic_epi64, _mm512_unpackhi_epi16, _mm512_unpackhi_epi32,
        _mm512_unpackhi_epi64, _mm512_unpackhi_epi8, _mm512_unpacklo_epi16, _mm512_unpacklo_epi32,
        _mm512_unpacklo_epi64, _mm512_unpacklo_epi8, _mm512_xor_si512, _mm_prefetch, _mm_sfence,
        _MM_HINT_T0, _MM_HINT_T1,
    };

    use super::{extend, matrix, mul, FOLD};

    #[inline]
    pub(super) fn available() -> bool {
        #[cfg(all(
            target_feature = "avx512f",
            target_feature = "avx512bw",
            target_feature = "avx512vbmi",
            target_feature = "gfni",
            target_feature = "vpclmulqdq"
        ))]
        return true;
        #[cfg(all(
            feature = "std",
            not(all(
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            ))
        ))]
        return std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("avx512vbmi")
            && std::is_x86_feature_detected!("gfni")
            && std::is_x86_feature_detected!("vpclmulqdq");
        #[cfg(not(any(
            feature = "std",
            all(
                target_feature = "avx512f",
                target_feature = "avx512bw",
                target_feature = "avx512vbmi",
                target_feature = "gfni",
                target_feature = "vpclmulqdq"
            )
        )))]
        false
    }

    /// 64 bytes, aligned so that a vector load or store of them is one line.
    #[derive(Clone, Copy)]
    #[repr(C, align(64))]
    struct Line<T>(T);

    /// Index of the 8 x 8 byte transpose: byte `8 i + w` of the result is
    /// byte `8 w + i` of the input.
    static TRANSPOSE8: Line<[u8; 64]> = Line(index(0));

    /// The same, with the bytes of each result qword in reverse order: byte
    /// `8 i + 7 - w` of the result is byte `8 w + i` of the input.
    static TRANSPOSE8_REVERSED: Line<[u8; 64]> = Line(index(1));

    /// For eight windows of 16 bytes in two vectors (window `w` at bytes
    /// `16 w ..`): byte `8 i + w` of the result is byte `8 g + i` of window
    /// `w`, for half `g` 0 and 1.
    static WINDOWS16: [Line<[u8; 64]>; 2] = [Line(index(2)), Line(index(3))];

    /// The inverse arrangement for the sums: the 16 output bytes `o` of
    /// eight windows, byte `8 o + w` of two vectors, back to sixteen bytes
    /// per window, windows `4 h ..` for half `h`.
    static WINDOWS_OUT: [Line<[u8; 64]>; 2] = [Line(index(4)), Line(index(5))];

    /// Four elements (byte `16 c + o` is byte `o` of element `c`) to sixteen
    /// dwords: byte `4 o + c` of the result is byte `16 c + o`.
    static DWORDS_OF_BYTES: Line<[u8; 64]> = Line(index(6));

    /// The inverse: byte `16 c + o` of the result is byte `4 o + c`.
    static BYTES_OF_DWORDS: Line<[u8; 64]> = Line(index(7));

    /// The three rounds of the 64 x 8 byte transpose of eight windows of 64
    /// bytes, two tables (by the half of the positions) per round. Round 1
    /// takes windows `2 a, 2 a + 1` to byte `2 q + b` (window `2 a + b`,
    /// position `32 h + q`); round 2 takes two of those to byte `4 q + w`
    /// (window `4 b + w`, position `16 h + q`); round 3 takes two of those
    /// to byte `8 i + w` (window `w`, position `8 g + i`).
    static STAGE: [Line<[u8; 64]>; 6] = [
        Line(index(8)),
        Line(index(9)),
        Line(index(10)),
        Line(index(11)),
        Line(index(12)),
        Line(index(13)),
    ];

    /// The rows of the matrices of eight weights (two vectors, byte
    /// `16 c + o` is byte `o` of weight `c`), output bytes `8 h ..` for
    /// table `h`: byte `8 j + 7 - c` is byte `8 h + j` of weight `c`.
    static ROWS: [Line<[u8; 64]>; 2] = [Line(index(14)), Line(index(15))];

    /// The bytes `128, 64, ..., 1` in each qword: with the rows above as
    /// the matrix operand, `vgf2p8affineqb` gives the matrices of `matrix`.
    const UNIT_BYTES_REVERSED: i64 = 0x0102_0408_1020_4080;

    /// The bytes `1, 2, 4, ..., 128` in each qword: with the data as the
    /// matrix operand, `vgf2p8affineqb` transposes each 8 x 8 bit block.
    const UNIT_BYTES: i64 = 0x8040_2010_0804_0201u64 as i64;

    /// The byte index vectors above, by number, from the formulas in their
    /// comments.
    const fn index(table: usize) -> [u8; 64] {
        let mut out = [0u8; 64];
        let mut p = 0;
        while p < 64 {
            out[p] = match table {
                0 => 8 * (p % 8) + p / 8,
                1 => 8 * (7 - p % 8) + p / 8,
                2 => 16 * (p % 8) + p / 8,
                3 => 16 * (p % 8) + 8 + p / 8,
                4 => 8 * (p % 16) + p / 16,
                5 => 8 * (p % 16) + 4 + p / 16,
                6 => 16 * (p % 4) + p / 4,
                7 => 4 * (p % 16) + p / 16,
                // Round 1, half h: byte p = 2 q + b from position 32 h + q
                // of source b.
                8 | 9 => 64 * (p % 2) + 32 * (table - 8) + p / 2,
                // Round 2, h % 2 = table - 10: byte p = 4 q + w from source
                // w / 2, byte 2 (16 (h % 2) + q) + w % 2.
                10 | 11 => 64 * ((p % 4) / 2) + 2 * (16 * (table - 10) + p / 4) + p % 2,
                // Round 3, g % 2 = table - 12: byte p = 8 i + w from source
                // w / 4, byte 4 (8 (g % 2) + i) + w % 4.
                12 | 13 => 64 * ((p % 8) / 4) + 4 * (8 * (table - 12) + p / 8) + p % 4,
                // Matrix rows, h = table - 14: byte p = 8 j + 7 - c is byte
                // 16 c + 8 h + j of the pair of vectors.
                _ => 16 * (7 - p % 8) + 8 * (table - 14) + p / 8,
            } as u8;
            p += 1;
        }
        out
    }

    // The helpers are compiled with the kernels' features and inlined into
    // them; calling them from a function with those features is safe.

    /// An element in each of the four 128-bit lanes.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn splat(x: u128) -> __m512i {
        let (lo, hi) = (x as i64, (x >> 64) as i64);
        _mm512_set_epi64(hi, lo, hi, lo, hi, lo, hi, lo)
    }

    /// The sum of the four lanes.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn lane_sum(x: __m512i) -> u128 {
        let mut lanes = Line([0u128; 4]);
        // SAFETY: `lanes` is 64 writable bytes.
        unsafe { _mm512_storeu_si512((&raw mut lanes.0).cast(), x) };
        lanes.0[0] ^ lanes.0[1] ^ lanes.0[2] ^ lanes.0[3]
    }

    /// The unreduced product of `a` and `b` in each lane:
    /// `lo + mid * x^64 + hi * x^128`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn product(a: __m512i, b: __m512i) -> (__m512i, __m512i, __m512i) {
        (
            _mm512_clmulepi64_epi128::<0x00>(a, b),
            _mm512_xor_si512(
                _mm512_clmulepi64_epi128::<0x01>(a, b),
                _mm512_clmulepi64_epi128::<0x10>(a, b),
            ),
            _mm512_clmulepi64_epi128::<0x11>(a, b),
        )
    }

    /// `low + middle * x^64`, reduced, in each lane.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn reduce2(low: __m512i, middle: __m512i) -> __m512i {
        let fold = splat(FOLD as u128);
        // The low half of `middle` moves up 64 bits; its high half is a
        // multiple of x^128 and comes back as a multiple of `FOLD`.
        let up = _mm512_maskz_unpacklo_epi64(0xaa, middle, middle);
        let back = _mm512_clmulepi64_epi128::<0x01>(middle, fold);
        _mm512_ternarylogic_epi64::<0x96>(low, up, back)
    }

    /// `lo + mid * x^64 + hi * x^128`, reduced, in each lane.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn reduce3(lo: __m512i, mid: __m512i, hi: __m512i) -> __m512i {
        let fold = splat(FOLD as u128);
        // As in the portable `reduce3`: `hi * x^128` moves into `mid`.
        let up = _mm512_maskz_unpacklo_epi64(0xaa, hi, hi);
        let back = _mm512_clmulepi64_epi128::<0x01>(hi, fold);
        reduce2(lo, _mm512_ternarylogic_epi64::<0x96>(mid, up, back))
    }

    /// The product in each lane.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn mul4(a: __m512i, b: __m512i) -> __m512i {
        let (lo, mid, hi) = product(a, b);
        reduce3(lo, mid, hi)
    }

    /// A multiplier `t` in each lane, with `t * x^64`: a product is then
    /// four carry-less multiplications and one to reduce.
    #[derive(Clone, Copy)]
    struct Fixed {
        t: __m512i,
        shifted: __m512i,
    }

    /// `t` as a multiplier; `t * x^64` with the vector reduction (the
    /// scalar product is a long table loop).
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn fixed(t: u128) -> Fixed {
        fixed_lanes(splat(t))
    }

    /// The product `a * b` as a multiplier, computed in the vector unit.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn fixed_product(a: u128, b: u128) -> Fixed {
        fixed_lanes(mul4(splat(a), splat(b)))
    }

    /// The multiplier with `t` in every lane.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn fixed_lanes(t: __m512i) -> Fixed {
        Fixed {
            t,
            shifted: reduce2(_mm512_setzero_si512(), t),
        }
    }

    /// `t * v` in each lane.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn mul_fixed(f: Fixed, v: __m512i) -> __m512i {
        // t * v = t * v.low + (t * x^64) * v.high.
        let low = _mm512_xor_si512(
            _mm512_clmulepi64_epi128::<0x00>(f.t, v),
            _mm512_clmulepi64_epi128::<0x10>(f.shifted, v),
        );
        let middle = _mm512_xor_si512(
            _mm512_clmulepi64_epi128::<0x01>(f.t, v),
            _mm512_clmulepi64_epi128::<0x11>(f.shifted, v),
        );
        reduce2(low, middle)
    }

    /// # Safety
    /// `p` points to 64 readable bytes.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn load<T>(p: *const T) -> __m512i {
        // SAFETY: the caller guarantees the bytes.
        unsafe { _mm512_loadu_si512(p.cast()) }
    }

    /// # Safety
    /// `p` points to 64 writable bytes.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn store<T>(p: *mut T, x: __m512i) {
        // SAFETY: the caller guarantees the bytes.
        unsafe { _mm512_storeu_si512(p.cast(), x) }
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn index_vector(index: &Line<[u8; 64]>) -> __m512i {
        // SAFETY: the line is 64 readable bytes.
        unsafe { load(index.0.as_ptr()) }
    }

    // fold_low_bits ------------------------------------------------------
    //
    // A window of 2^k bits is 8 M bytes (M = 2^(k - 6) words); its sum is a
    // GF(2)-linear map of those bytes to the 16 bytes of an element. The
    // part from input byte `i` to output byte `o` is an 8 x 8 bit matrix,
    // applied by `vgf2p8affineqb` to every byte of a qword at once. Eight
    // windows at a time: their bytes are transposed so that qword `i` holds
    // byte `i` of each window; that qword, in every lane of a vector, meets
    // the matrices of eight output bytes, one per lane. Two such products
    // per input byte give the sixteen output bytes of the eight windows.

    pub(super) const MATRICES: usize = 128 * 16;

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn fold_low_bits(words: &[u64], k: u32, weights: &[u128], out: &mut [u128]) {
        // Matrix `16 i + o`: input byte `i` to output byte `o`.
        let mut matrices = Line([0u64; MATRICES]);
        let (lo, hi) = (index_vector(&ROWS[0]), index_vector(&ROWS[1]));
        let unit = _mm512_set1_epi64(UNIT_BYTES_REVERSED);
        for (i, w) in weights.as_chunks::<8>().0.iter().enumerate() {
            // SAFETY: `w` is eight elements (two vectors); matrices
            // `16 i .. 16 i + 16` are inside the table.
            unsafe {
                let (a, b) = (load(w.as_ptr()), load(w.as_ptr().add(4)));
                for (h, idx) in [lo, hi].into_iter().enumerate() {
                    let rows = _mm512_permutex2var_epi8(a, idx, b);
                    let m = _mm512_gf2p8affine_epi64_epi8::<0>(unit, rows);
                    store(matrices.0.as_mut_ptr().add(16 * i + 8 * h), m);
                }
            }
        }
        match k {
            6 => fold_low_windows::<1>(words, &matrices.0, out),
            7 => fold_low_windows::<2>(words, &matrices.0, out),
            8 => fold_low_windows::<4>(words, &matrices.0, out),
            9 => fold_low_windows::<8>(words, &matrices.0, out),
            _ => fold_low_windows::<16>(words, &matrices.0, out),
        }
    }

    /// The windows of `M` words each, eight at a time; the last ones through
    /// a zero-padded copy.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn fold_low_windows<const M: usize>(
        words: &[u64],
        matrices: &[u64; MATRICES],
        out: &mut [u128],
    ) {
        let (groups, dst) = out.as_chunks_mut::<8>();
        let full = groups.len();
        let mut columns = Line([0u64; 128]);
        for (j, group) in groups.iter_mut().enumerate() {
            // SAFETY: window group `j` is the 8 M words `8 M j ..` of
            // `words`, which holds `8 M` words per group; `columns` is
            // `128 >= 8 M` qwords and `group` 8 elements.
            unsafe {
                columns8::<M>(words.as_ptr().add(8 * M * j), columns.0.as_mut_ptr());
                sums8::<M>(columns.0.as_ptr(), matrices, group.as_mut_ptr());
            }
        }
        if !dst.is_empty() {
            let mut padded = [0u64; 128];
            let src = &words[8 * M * full..];
            padded[..src.len()].copy_from_slice(src);
            let mut sums = [0u128; 8];
            // SAFETY: `padded` holds 8 M <= 128 words, `columns` 128
            // qwords, `sums` 8 elements.
            unsafe {
                columns8::<M>(padded.as_ptr(), columns.0.as_mut_ptr());
                sums8::<M>(columns.0.as_ptr(), matrices, sums.as_mut_ptr());
            }
            dst.copy_from_slice(&sums[..dst.len()]);
        }
    }

    /// The column bytes of eight windows of `M` words: qword `i` holds byte
    /// `i` of each window.
    ///
    /// # Safety
    /// `src` points to `8 M` readable words, `c` to `8 M` writable qwords.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn columns8<const M: usize>(src: *const u64, c: *mut u64) {
        // SAFETY: the reads are inside the `8 M` words of `src`, the writes
        // inside the `8 M` qwords of `c`.
        unsafe {
            if M == 1 {
                let x = load(src);
                store(c, _mm512_permutexvar_epi8(index_vector(&TRANSPOSE8), x));
            } else if M == 2 {
                let (x0, x1) = (load(src), load(src.add(8)));
                for (g, idx) in WINDOWS16.iter().enumerate() {
                    let y = _mm512_permutex2var_epi8(x0, index_vector(idx), x1);
                    store(c.add(8 * g), y);
                }
            } else if M == 8 {
                // Three rounds of two-vector byte permutations: windows in
                // pairs, then fours, then all eight.
                let w: [__m512i; 8] = core::array::from_fn(|v| load(src.add(8 * v)));
                let s1 = [index_vector(&STAGE[0]), index_vector(&STAGE[1])];
                let y1: [__m512i; 8] = core::array::from_fn(|v| {
                    _mm512_permutex2var_epi8(w[2 * (v / 2)], s1[v % 2], w[2 * (v / 2) + 1])
                });
                let s2 = [index_vector(&STAGE[2]), index_vector(&STAGE[3])];
                // y1[2 a + h]: windows 2 a, 2 a + 1, positions 32 h ..
                let y2: [__m512i; 8] = core::array::from_fn(|v| {
                    let (b, h2) = (v / 4, v % 4);
                    let (lo, hi) = (y1[2 * (2 * b) + h2 / 2], y1[2 * (2 * b + 1) + h2 / 2]);
                    _mm512_permutex2var_epi8(lo, s2[h2 % 2], hi)
                });
                let s3 = [index_vector(&STAGE[4]), index_vector(&STAGE[5])];
                // y2[4 b + h2]: windows 4 b .. 4 b + 4, positions 16 h2 ..
                for g in 0..8 {
                    let y = _mm512_permutex2var_epi8(y2[g / 2], s3[g % 2], y2[4 + g / 2]);
                    store(c.add(8 * g), y);
                }
            } else {
                let t = index_vector(&TRANSPOSE8);
                for g in 0..M {
                    // Qword `g` of each window.
                    let at = |w: usize| *src.add(w * M + g) as i64;
                    let x =
                        _mm512_set_epi64(at(7), at(6), at(5), at(4), at(3), at(2), at(1), at(0));
                    store(c.add(8 * g), _mm512_permutexvar_epi8(t, x));
                }
            }
        }
    }

    /// The sums of eight windows of `M` words from their column bytes.
    ///
    /// # Safety
    /// `columns` points to `8 M` readable qwords, `dst` to 8 writable
    /// elements.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn sums8<const M: usize>(
        columns: *const u64,
        matrices: &[u64; MATRICES],
        dst: *mut u128,
    ) {
        let (mut low, mut high) = (_mm512_setzero_si512(), _mm512_setzero_si512());
        let m = matrices.as_ptr();
        for i in 0..8 * M {
            // SAFETY: column `i` is inside the `8 M` qwords; matrices
            // `16 i .. 16 i + 16` are inside the table.
            let (x, a, b) = unsafe {
                (
                    _mm512_set1_epi64(*columns.add(i) as i64),
                    load(m.add(16 * i)),
                    load(m.add(16 * i + 8)),
                )
            };
            low = _mm512_xor_si512(low, _mm512_gf2p8affine_epi64_epi8::<0>(x, a));
            high = _mm512_xor_si512(high, _mm512_gf2p8affine_epi64_epi8::<0>(x, b));
        }
        // Byte `8 o + w` of (low, high) is byte `o` of the sum of window `w`.
        for (h, idx) in WINDOWS_OUT.iter().enumerate() {
            let y = _mm512_permutex2var_epi8(low, index_vector(idx), high);
            // SAFETY: elements `4 h .. 4 h + 4` are inside `dst`.
            unsafe { store(dst.add(4 * h), y) };
        }
    }

    // fold_high_bits -----------------------------------------------------
    //
    // The same linear map with the bits of a column spread over rows. Eight
    // rows and 64 columns (one qword of each row) at a time: a byte
    // transpose and a bit transpose (`vgf2p8affineqb` with the data as the
    // matrix) give one byte per column holding its eight row bits; sixteen
    // products with that group's matrices give the sixteen bytes of the
    // column sums. The sums of 64 columns (a tile) are sixteen byte planes
    // (plane `o` holds byte `o` of each column), in registers while a tile
    // meets the groups of a block and in `planes` between blocks.
    //
    // A block is `GROUPS` groups of rows; a pass of a block is one line
    // (eight qwords, eight tiles) of each of its rows, so a block reads its
    // rows front to back. The column bytes of a pass sit in one of two small
    // tables: while the tiles of pass `p` meet their groups, the column
    // bytes of pass `p + 1` are made into the other table, a share after
    // each tile, so that the shuffles of the transposes run beside the
    // products. Meanwhile the next block is prefetched into L2 in memory
    // order, a share after each tile as well: the passes of a block read
    // each row a line at a time, an order the hardware prefetchers do not
    // follow, and the rows of a block are adjacent.

    /// Groups of eight rows in a block.
    const GROUPS: usize = 8;

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn fold_high_bits(rows: &[u64], cols_log: u32, weights: &[u128], out: &mut [u128]) {
        to_planes(out);
        fold_high_bits_planes(rows, cols_log, weights, out);
        from_planes(out);
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn to_planes(x: &mut [u128]) {
        for tile in x.as_chunks_mut::<64>().0 {
            to_columns(tile);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn from_planes(x: &mut [u128]) {
        for tile in x.as_chunks_mut::<64>().0 {
            from_columns(tile);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn fold_high_bits_planes(
        rows: &[u64],
        cols_log: u32,
        weights: &[u128],
        planes: &mut [u128],
    ) {
        let per_row = 2usize << (cols_log - 7); // qwords, and tiles
                                                // Tiles per pass and passes per block.
        let width = per_row.min(8);
        let passes = per_row / width;
        let height = weights.len();
        let base = rows.as_ptr();
        let (tiles, _) = planes.as_chunks_mut::<64>();
        let zero = _mm512_setzero_si512();
        let (rev, unit) = (
            index_vector(&TRANSPOSE8_REVERSED),
            _mm512_set1_epi64(UNIT_BYTES),
        );
        let (lo, hi, unit_rev) = (
            index_vector(&ROWS[0]),
            index_vector(&ROWS[1]),
            _mm512_set1_epi64(UNIT_BYTES_REVERSED),
        );
        // Matrix `16 g + o`: group `g` of the block to output byte `o`.
        let mut matrices = Line([0u64; 16 * GROUPS]);
        // Two tables; entry `GROUPS j + g` of one: the column bytes of tile
        // `j` of a pass from group `g`.
        let mut tables = Line([[zero; 8 * GROUPS]; 2]);
        let tables = tables.0.as_mut_ptr();
        // SAFETY: `p % 2` is a table.
        let table = |p: usize| unsafe { tables.add(p % 2).cast::<__m512i>() };
        for first in (0..height).step_by(8 * GROUPS) {
            let count = (height - first).min(8 * GROUPS);
            // An even number of groups: the last one may be all zero.
            let used = count.div_ceil(16) * 2;
            for g in 0..used {
                let start = (first + 8 * g).min(first + count);
                let w = &weights[start..(start + 8).min(first + count)];
                let m = &mut matrices.0[16 * g..16 * g + 16];
                if let Ok(w) = <&[u128; 8]>::try_from(w) {
                    // SAFETY: `w` is eight elements (two vectors), `m`
                    // sixteen qwords (two vectors).
                    unsafe {
                        let (a, b) = (load(w.as_ptr()), load(w.as_ptr().add(4)));
                        for (h, idx) in [lo, hi].into_iter().enumerate() {
                            let rows = _mm512_permutex2var_epi8(a, idx, b);
                            let x = _mm512_gf2p8affine_epi64_epi8::<0>(unit_rev, rows);
                            store(m.as_mut_ptr().add(8 * h), x);
                        }
                    }
                } else {
                    for (o, m) in m.iter_mut().enumerate() {
                        *m = matrix(w, o);
                    }
                }
            }
            // The column bytes of group `g` in pass `p` into `table`.
            let group = |g: usize, p: usize, table: *mut __m512i| {
                let row0 = first + 8 * g;
                let live = (first + count).saturating_sub(row0).min(8);
                // SAFETY: rows `row0 .. row0 + live` are inside `rows`, and
                // qwords `width p .. width (p + 1)` inside each; entries
                // `GROUPS j + g`, `j < width`, inside the table.
                unsafe {
                    column_bytes(
                        base.add(row0 * per_row + width * p),
                        per_row,
                        live,
                        width,
                        table.add(g),
                        rev,
                        unit,
                    );
                }
            };
            for g in 0..used {
                group(g, 0, table(0));
            }
            // The lines of the next block, a share per tile.
            let next = (first + count..(first + count + 8 * GROUPS).min(height)).len();
            let far_lines = (8 * per_row * next).div_ceil(64);
            let far_share = far_lines.div_ceil(per_row);
            let far = base.wrapping_add((first + count) * per_row).cast::<u8>();
            let mut far_at = 0;
            for p in 0..passes {
                let (cur, next) = (table(p), table(p + 1));
                for j in 0..width {
                    let stop = (far_at + far_share).min(far_lines);
                    while far_at < stop {
                        // A prefetch is a hint and accesses no memory.
                        // (Safe from Rust 1.90 on; the block is for 1.89.)
                        #[allow(unused_unsafe)]
                        // SAFETY: as above.
                        unsafe {
                            _mm_prefetch::<_MM_HINT_T1>(far.wrapping_add(64 * far_at).cast());
                        }
                        far_at += 1;
                    }
                    // SAFETY: the column bytes of tile `j` for groups
                    // `0 .. used` are entries `GROUPS j ..` of `cur`, their
                    // matrices inside `matrices`.
                    unsafe {
                        tile_sums(
                            &mut tiles[width * p + j],
                            cur.add(GROUPS * j),
                            matrices.0.as_ptr(),
                            used,
                        );
                    }
                    if p + 1 < passes {
                        // This tile's share of the next pass's column bytes.
                        for g in j * used / width..(j + 1) * used / width {
                            group(g, p + 1, next);
                        }
                    }
                }
            }
        }
    }

    /// The column bytes of qwords `0 .. width` of eight rows (`live` of
    /// them read, the others zero) from `src`, a row every `stride` qwords,
    /// into entries `GROUPS j` of `table`, `j < width`.
    ///
    /// # Safety
    /// Rows `0 .. live` of `src` have `width` readable qwords; the entries
    /// are inside `table`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn column_bytes(
        src: *const u64,
        stride: usize,
        live: usize,
        width: usize,
        table: *mut __m512i,
        rev: __m512i,
        unit: __m512i,
    ) {
        if live == 0 {
            // Zero matrices: these entries are not read into the sums.
            return;
        }
        let x: [__m512i; 8] = if width == 8 && live == 8 {
            // SAFETY: as the caller guarantees.
            core::array::from_fn(|r| unsafe { load(src.add(r * stride)) })
        } else {
            let mask = ((1u16 << width) - 1) as u8;
            core::array::from_fn(|r| {
                if r < live {
                    // SAFETY: the mask keeps the access to the `width`
                    // readable qwords of the row.
                    unsafe { _mm512_maskz_loadu_epi64(mask, src.add(r * stride).cast()) }
                } else {
                    _mm512_setzero_si512()
                }
            })
        };
        // Qword `j` of each row, then the column bytes: byte `8 i + c` of
        // entry `j` holds column `8 i + c`, bit `r` from row `r`.
        for (j, v) in transpose8(x).into_iter().take(width).enumerate() {
            let y = _mm512_permutexvar_epi8(rev, v);
            // SAFETY: as the caller guarantees.
            unsafe {
                store(
                    table.add(GROUPS * j),
                    _mm512_gf2p8affine_epi64_epi8::<0>(unit, y),
                )
            };
        }
    }

    /// Adds to the sums of a tile (sixteen vectors, `to_columns` layout) the
    /// products of `groups` column-byte vectors with their matrices.
    ///
    /// # Safety
    /// `columns` points to `groups` readable vectors, `matrices` to
    /// `16 groups` readable qwords; `groups` is even.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn tile_sums(
        tile: &mut [u128; 64],
        columns: *const __m512i,
        matrices: *const u64,
        groups: usize,
    ) {
        let p = tile.as_mut_ptr();
        let mut acc = [_mm512_setzero_si512(); 16];
        for (o, acc) in acc.iter_mut().enumerate() {
            // SAFETY: the tile is 64 elements, 16 vectors.
            *acc = unsafe { load(p.add(4 * o)) };
        }
        let mut g = 0;
        while g < groups {
            // SAFETY: entries `g, g + 1` are inside the `groups` vectors.
            let (c0, c1) = unsafe { (*columns.add(g), *columns.add(g + 1)) };
            // Matrices `16 g ..` (base and displacement, so that each
            // product is one fused instruction).
            // SAFETY: `16 g + 32 <= 16 groups`.
            let m = unsafe { matrices.add(16 * g) };
            macro_rules! pair {
                ($o:literal) => {
                    let (y0, y1): (__m512i, __m512i);
                    // SAFETY: matrices `16 g + o` and `16 g + 16 + o` are
                    // inside the table.
                    unsafe {
                        core::arch::asm!(
                            "vgf2p8affineqb {y0}, {c0}, qword ptr [{m} + {d0}]{{1to8}}, 0",
                            "vgf2p8affineqb {y1}, {c1}, qword ptr [{m} + {d1}]{{1to8}}, 0",
                            y0 = out(zmm_reg) y0,
                            y1 = out(zmm_reg) y1,
                            c0 = in(zmm_reg) c0,
                            c1 = in(zmm_reg) c1,
                            m = in(reg) m,
                            d0 = const 8 * $o,
                            d1 = const 8 * (16 + $o),
                            options(pure, readonly, nostack, preserves_flags),
                        );
                    }
                    acc[$o] = _mm512_ternarylogic_epi64::<0x96>(acc[$o], y0, y1);
                };
            }
            pair!(0);
            pair!(1);
            pair!(2);
            pair!(3);
            pair!(4);
            pair!(5);
            pair!(6);
            pair!(7);
            pair!(8);
            pair!(9);
            pair!(10);
            pair!(11);
            pair!(12);
            pair!(13);
            pair!(14);
            pair!(15);
            g += 2;
        }
        for (o, acc) in acc.iter().enumerate() {
            // SAFETY: as for the loads.
            unsafe { store(p.add(4 * o), *acc) };
        }
    }

    /// The transpose of an 8 x 8 matrix of qwords, row `i` in vector `i`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn transpose8(x: [__m512i; 8]) -> [__m512i; 8] {
        // Rows (2 i, 2 i + 1) interleaved by qword: lane `l` of `a[2 i]`
        // holds column `2 l`, of `a[2 i + 1]` column `2 l + 1`.
        let a: [__m512i; 8] = core::array::from_fn(|k| {
            let (i, odd) = (k / 2, k % 2 == 1);
            if odd {
                _mm512_unpackhi_epi64(x[2 * i], x[2 * i + 1])
            } else {
                _mm512_unpacklo_epi64(x[2 * i], x[2 * i + 1])
            }
        });
        // Then lanes (0, 2) and (1, 3) of two such pairs: `b[k]` for pairs
        // (0, 1) and (2, 3) of rows; then of those, across the halves.
        let b = [
            _mm512_shuffle_i64x2::<0x88>(a[0], a[2]),
            _mm512_shuffle_i64x2::<0xdd>(a[0], a[2]),
            _mm512_shuffle_i64x2::<0x88>(a[1], a[3]),
            _mm512_shuffle_i64x2::<0xdd>(a[1], a[3]),
            _mm512_shuffle_i64x2::<0x88>(a[4], a[6]),
            _mm512_shuffle_i64x2::<0xdd>(a[4], a[6]),
            _mm512_shuffle_i64x2::<0x88>(a[5], a[7]),
            _mm512_shuffle_i64x2::<0xdd>(a[5], a[7]),
        ];
        [
            _mm512_shuffle_i64x2::<0x88>(b[0], b[4]),
            _mm512_shuffle_i64x2::<0x88>(b[2], b[6]),
            _mm512_shuffle_i64x2::<0x88>(b[1], b[5]),
            _mm512_shuffle_i64x2::<0x88>(b[3], b[7]),
            _mm512_shuffle_i64x2::<0xdd>(b[0], b[4]),
            _mm512_shuffle_i64x2::<0xdd>(b[2], b[6]),
            _mm512_shuffle_i64x2::<0xdd>(b[1], b[5]),
            _mm512_shuffle_i64x2::<0xdd>(b[3], b[7]),
        ]
    }

    /// The transpose of a 16 x 16 matrix of dwords, row `i` in vector `i`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn transpose16(x: [__m512i; 16]) -> [__m512i; 16] {
        // Within each 128-bit lane: rows (2 i, 2 i + 1) interleaved by
        // dword, then rows (4 j .. 4 j + 4) by qword. Vector `m` of group
        // `j` then holds, in lane `l`, column `4 l + m` of rows `4 j ..`.
        let mut pairs = [_mm512_setzero_si512(); 16];
        for i in 0..8 {
            pairs[2 * i] = _mm512_unpacklo_epi32(x[2 * i], x[2 * i + 1]);
            pairs[2 * i + 1] = _mm512_unpackhi_epi32(x[2 * i], x[2 * i + 1]);
        }
        let mut quads = [[_mm512_setzero_si512(); 4]; 4];
        for (j, quad) in quads.iter_mut().enumerate() {
            let (lo0, hi0, lo1, hi1) = (
                pairs[4 * j],
                pairs[4 * j + 1],
                pairs[4 * j + 2],
                pairs[4 * j + 3],
            );
            *quad = [
                _mm512_unpacklo_epi64(lo0, lo1),
                _mm512_unpackhi_epi64(lo0, lo1),
                _mm512_unpacklo_epi64(hi0, hi1),
                _mm512_unpackhi_epi64(hi0, hi1),
            ];
        }
        // Then the 4 x 4 transpose of lanes, for each `m`.
        let mut out = [_mm512_setzero_si512(); 16];
        for m in 0..4 {
            let lanes = transpose4([quads[0][m], quads[1][m], quads[2][m], quads[3][m]]);
            for (l, lane) in lanes.into_iter().enumerate() {
                out[4 * l + m] = lane;
            }
        }
        out
    }

    /// 64 elements to 16 vectors of 64 bytes: byte `c` of vector `o` is byte
    /// `o` of element `c`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn to_columns(tile: &mut [u128; 64]) {
        let p = tile.as_mut_ptr();
        let gather = index_vector(&DWORDS_OF_BYTES);
        // SAFETY: the tile is 16 vectors.
        let x: [__m512i; 16] = core::array::from_fn(|q| unsafe { load(p.add(4 * q)) });
        // Dword `o` of vector `q`: byte `o` of elements `4 q .. 4 q + 4`.
        let rows = transpose16(x.map(|v| _mm512_permutexvar_epi8(gather, v)));
        for (o, row) in rows.into_iter().enumerate() {
            // SAFETY: as for the loads.
            unsafe { store(p.add(4 * o), row) };
        }
    }

    /// The inverse of `to_columns`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn from_columns(tile: &mut [u128; 64]) {
        let p = tile.as_mut_ptr();
        let scatter = index_vector(&BYTES_OF_DWORDS);
        // SAFETY: the tile is 16 vectors.
        let x: [__m512i; 16] = core::array::from_fn(|o| unsafe { load(p.add(4 * o)) });
        for (q, v) in transpose16(x).into_iter().enumerate() {
            // SAFETY: as for the loads.
            unsafe { store(p.add(4 * q), _mm512_permutexvar_epi8(scatter, v)) };
        }
    }

    // eq_round_pass ------------------------------------------------------

    /// Qword indices of the even and the odd elements of two vectors.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn halves(x0: __m512i, x1: __m512i) -> (__m512i, __m512i) {
        let even = _mm512_set_epi64(13, 12, 9, 8, 5, 4, 1, 0);
        let odd = _mm512_set_epi64(15, 14, 11, 10, 7, 6, 3, 2);
        (
            _mm512_permutex2var_epi64(x0, even, x1),
            _mm512_permutex2var_epi64(x0, odd, x1),
        )
    }

    /// Eight elements of a table after the fold, from `src[16 q ..]`, stored
    /// at `src[8 q ..]`, as (even, odd) elements.
    ///
    /// # Safety
    /// `p` points to the table, which holds `16 q + 16` elements.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn folded8(src: *const u128, dst: *mut u128, q: usize, r: Fixed) -> (__m512i, __m512i) {
        // SAFETY: elements `16 q .. 16 q + 16` of `src` and `8 q .. 8 q + 8`
        // of `dst` are inside their tables. In place (`src == dst`) the
        // stores go to elements read before (`q = 0`) or by an earlier step.
        unsafe {
            let s = src.add(16 * q);
            let (e0, o0) = halves(load(s), load(s.add(4)));
            let (e1, o1) = halves(load(s.add(8)), load(s.add(12)));
            let n0 = _mm512_xor_si512(e0, mul_fixed(r, _mm512_xor_si512(e0, o0)));
            let n1 = _mm512_xor_si512(e1, mul_fixed(r, _mm512_xor_si512(e1, o1)));
            store(dst.add(8 * q), n0);
            store(dst.add(8 * q + 4), n1);
            halves(n0, n1)
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn eq_round_pass(
        a: &mut [u128],
        b: &mut [u128],
        e: &[u128],
        r: Option<u128>,
    ) -> (u128, u128) {
        let (pa, pb) = (a.as_mut_ptr(), b.as_mut_ptr());
        // SAFETY: the shapes were checked (`check_eq_round`); in place, as
        // `pass` allows.
        unsafe { pass(pa, pb, pa, pb, e, r) }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn eq_round_into(
        a: &[u128],
        b: &[u128],
        e: &[u128],
        r: u128,
        out_a: &mut [u128],
        out_b: &mut [u128],
    ) -> (u128, u128) {
        // SAFETY: the shapes were checked (`check_eq_into`); the outputs are
        // other slices than the inputs.
        unsafe {
            pass(
                a.as_ptr(),
                b.as_ptr(),
                out_a.as_mut_ptr(),
                out_b.as_mut_ptr(),
                e,
                Some(r),
            )
        }
    }

    /// The round pass from `(sa, sb)` with the bound tables written to
    /// `(da, db)` (with `r`), then the sums over the pairs of those.
    ///
    /// # Safety
    /// With `r`: `sa`, `sb` hold `4 e.len()` elements and `da`, `db` hold
    /// `2 e.len()`, each output either equal to its input or disjoint from
    /// it. Without `r`: `sa`, `sb` hold `2 e.len()` elements (the outputs are
    /// not used).
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn pass(
        sa: *const u128,
        sb: *const u128,
        da: *mut u128,
        db: *mut u128,
        e: &[u128],
        r: Option<u128>,
    ) -> (u128, u128) {
        let zero = _mm512_setzero_si512();
        let (mut g1, mut ginf) = ([zero; 3], [zero; 3]);
        let steps = e.len() / 4;
        // A closure: a function with target features is not an `FnOnce`.
        #[allow(clippy::redundant_closure)]
        let fixed_r = r.map(|r| fixed(r));
        for q in 0..steps {
            // SAFETY: with `r`, the inputs hold `4 e.len() >= 16 q + 16`
            // elements and the outputs `2 e.len() >= 8 q + 8`; without, the
            // inputs hold `2 e.len() >= 8 q + 8`.
            let ((a0, a1), (b0, b1), ev) = unsafe {
                match fixed_r {
                    Some(r) => (
                        folded8(sa, da, q, r),
                        folded8(sb, db, q, r),
                        load(e.as_ptr().add(4 * q)),
                    ),
                    None => (
                        halves(load(sa.add(8 * q)), load(sa.add(8 * q + 4))),
                        halves(load(sb.add(8 * q)), load(sb.add(8 * q + 4))),
                        load(e.as_ptr().add(4 * q)),
                    ),
                }
            };
            // G1 and Ginf of the four pairs, multiplied by `e` unreduced.
            let one = mul4(a1, b1);
            let inf = mul4(_mm512_xor_si512(a0, a1), _mm512_xor_si512(b0, b1));
            let (l, m, h) = product(ev, one);
            g1 = [
                _mm512_xor_si512(g1[0], l),
                _mm512_xor_si512(g1[1], m),
                _mm512_xor_si512(g1[2], h),
            ];
            let (l, m, h) = product(ev, inf);
            ginf = [
                _mm512_xor_si512(ginf[0], l),
                _mm512_xor_si512(ginf[1], m),
                _mm512_xor_si512(ginf[2], h),
            ];
        }
        let mut sum1 = lane_sum(reduce3(g1[0], g1[1], g1[2]));
        let mut suminf = lane_sum(reduce3(ginf[0], ginf[1], ginf[2]));
        // The last pairs one at a time.
        for (k, &ek) in e.iter().enumerate().skip(4 * steps) {
            // SAFETY: as above, for pair `k < e.len()`.
            let pair = |s: *const u128, d: *mut u128| unsafe {
                match r {
                    Some(r) => {
                        let mut out = [0; 2];
                        for (j, o) in out.iter_mut().enumerate() {
                            let (x0, x1) = (*s.add(4 * k + 2 * j), *s.add(4 * k + 2 * j + 1));
                            *o = x0 ^ mul(r, x0 ^ x1);
                        }
                        *d.add(2 * k) = out[0];
                        *d.add(2 * k + 1) = out[1];
                        (out[0], out[1])
                    }
                    None => (*s.add(2 * k), *s.add(2 * k + 1)),
                }
            };
            let (a0, a1) = pair(sa, da);
            let (b0, b1) = pair(sb, db);
            sum1 ^= mul(ek, mul(a1, b1));
            suminf ^= mul(ek, mul(a0 ^ a1, b0 ^ b1));
        }
        (sum1, suminf)
    }

    // fold_values --------------------------------------------------------
    //
    // Four outputs at a time: the 2^k inputs of an output, four per vector,
    // times the weights in the same lanes, summed unreduced; then a 4 x 4
    // transpose turns the four vectors of lane sums into one vector of the
    // four outputs, reduced once.

    /// How far ahead of its reads [`fold_values`] prefetches, in elements.
    const FOLD_AHEAD: usize = 512;

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn fold_values(src: &[u128], k: u32, weights: &[u128], out: &mut [u128]) {
        let per = 1usize << k;
        let q = per / 4;
        let zero = _mm512_setzero_si512();
        let mut wv = [zero; 16];
        for (v, w) in wv.iter_mut().enumerate().take(q) {
            // SAFETY: weights `4 v .. 4 v + 4` are inside `weights` (2^k).
            *w = unsafe { load(weights.as_ptr().add(4 * v)) };
        }
        let full = (src.len() / (4 * per)).min(out.len() / 4);
        for g in 0..full {
            let mut sums = [[zero; 3]; 4];
            for (t, sum) in sums.iter_mut().enumerate() {
                let base = (4 * g + t) * per;
                for (v, &w) in wv.iter().enumerate().take(q) {
                    // The line `FOLD_AHEAD` elements on; past the end of
                    // `src` the address is only a hint.
                    let next = src.as_ptr().wrapping_add(base + 4 * v + FOLD_AHEAD);
                    // (Safe from Rust 1.90 on; the block is for 1.89.)
                    #[allow(unused_unsafe)]
                    // SAFETY: a prefetch accesses no memory.
                    unsafe {
                        _mm_prefetch::<_MM_HINT_T0>(next.cast())
                    };
                    // SAFETY: elements `base + 4 v .. + 4` are inside the
                    // `4 (g + 1) per <= src.len()` of `src`.
                    let x = unsafe { load(src.as_ptr().add(base + 4 * v)) };
                    let (l, m, h) = product(x, w);
                    sum[0] = _mm512_xor_si512(sum[0], l);
                    sum[1] = _mm512_xor_si512(sum[1], m);
                    sum[2] = _mm512_xor_si512(sum[2], h);
                }
            }
            // Lane `t` of part `i`: the sum of the lanes of output `t`.
            let part = |i: usize| {
                let c = transpose4([sums[0][i], sums[1][i], sums[2][i], sums[3][i]]);
                _mm512_ternarylogic_epi64::<0x96>(c[0], c[1], _mm512_xor_si512(c[2], c[3]))
            };
            let r = reduce3(part(0), part(1), part(2));
            // SAFETY: outputs `4 g .. 4 g + 4` are inside `out`.
            unsafe { store(out.as_mut_ptr().add(4 * g), r) };
        }
        // The rest one at a time (entries past `src` are zero).
        for (j, o) in out.iter_mut().enumerate().skip(4 * full) {
            let mut acc = 0;
            for (c, &w) in weights.iter().enumerate() {
                if let Some(&x) = src.get(j * per + c) {
                    acc ^= mul(w, x);
                }
            }
            *o = acc;
        }
    }

    // store_values -------------------------------------------------------

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn store_values(src: &[u128], dst: &mut [u128]) {
        // Elements up to the first line of `dst` (16-byte aligned), then
        // whole lines past the caches, then the rest.
        let head = ((64 - dst.as_ptr() as usize % 64) % 64 / 16).min(dst.len());
        dst[..head].copy_from_slice(&src[..head]);
        let lines = (dst.len() - head) / 4;
        for i in 0..lines {
            let at = head + 4 * i;
            // SAFETY: elements `at .. at + 4` are inside both slices, and
            // `dst + at` is 64-byte aligned.
            unsafe {
                let x = load(src.as_ptr().add(at));
                _mm512_stream_si512(dst.as_mut_ptr().add(at).cast(), x);
            }
        }
        let done = head + 4 * lines;
        dst[done..].copy_from_slice(&src[done..]);
        // The streamed lines are ordered before the stores that follow.
        // (Safe from Rust 1.90 on; the block is for 1.89.)
        #[allow(unused_unsafe)]
        // SAFETY: a fence accesses no memory.
        unsafe {
            _mm_sfence();
        }
    }

    // window_products ----------------------------------------------------

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn window_products(w: u32, u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
        match w {
            1 => window::<1>(u, v, e, acc),
            2 => window::<2>(u, v, e, acc),
            _ => window3(u, v, e, acc),
        }
    }

    /// The transpose of four rows of four elements.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn transpose4(r: [__m512i; 4]) -> [__m512i; 4] {
        // Lanes (0, 2) and (1, 3) of each pair of rows, then of each pair of
        // those.
        let t0 = _mm512_shuffle_i64x2::<0x88>(r[0], r[1]);
        let t1 = _mm512_shuffle_i64x2::<0xdd>(r[0], r[1]);
        let t2 = _mm512_shuffle_i64x2::<0x88>(r[2], r[3]);
        let t3 = _mm512_shuffle_i64x2::<0xdd>(r[2], r[3]);
        [
            _mm512_shuffle_i64x2::<0x88>(t0, t2),
            _mm512_shuffle_i64x2::<0x88>(t1, t3),
            _mm512_shuffle_i64x2::<0xdd>(t0, t2),
            _mm512_shuffle_i64x2::<0xdd>(t1, t3),
        ]
    }

    /// The 2^W values of four suffixes from `p`, value `x` of suffix `s` in
    /// lane `s` of vector `x`.
    ///
    /// # Safety
    /// `p` points to `4 * 2^W` readable elements.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn suffix_lanes<const W: usize>(p: *const u128, out: &mut [__m512i; 27]) {
        // SAFETY: the loads are inside the `4 * 2^W` elements.
        unsafe {
            if W == 1 {
                let (even, odd) = halves(load(p), load(p.add(4)));
                out[0] = even;
                out[1] = odd;
            } else {
                let n2 = 1 << W;
                for h in 0..n2 / 4 {
                    let rows = [0, 1, 2, 3].map(|s| load(p.add(s * n2 + 4 * h)));
                    let cols = transpose4(rows);
                    out[4 * h..4 * h + 4].copy_from_slice(&cols);
                }
            }
        }
    }

    // Replicate input byte i of each of the eight words across all qword lanes.
    const COLUMN_INDICES: [[u8; 64]; 8] = {
        let mut indices = [[0; 64]; 8];
        let mut i = 0;
        while i < 8 {
            let mut b = 0;
            while b < 64 {
                indices[i][b] = (8 * (b % 8) + i) as u8;
                b += 1;
            }
            i += 1;
        }
        indices
    };

    // After transposing four rows of word pairs, window j has its four
    // suffix values in the even (or odd) byte positions of each qword.
    const fn pair_out(h: usize) -> [u8; 64] {
        let mut v = [0; 64];
        let mut i = 0;
        while i < 64 {
            v[i] = (8 * (i % 16) + 2 * (i / 16) + h) as u8;
            i += 1;
        }
        v
    }
    static PAIR_OUT: [Line<[u8; 64]>; 2] = [Line(pair_out(0)), Line(pair_out(1))];
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn fold_column_pair(input: __m512i, m: &[[__m512i; 2]; 8]) -> [__m512i; 2] {
        let mut lo = _mm512_setzero_si512();
        let mut hi = lo;
        for i in 0..8 {
            // SAFETY: each index row is exactly one vector.
            let col = _mm512_permutexvar_epi8(unsafe { load(COLUMN_INDICES[i].as_ptr()) }, input);
            lo = _mm512_xor_si512(lo, _mm512_gf2p8affine_epi64_epi8::<0>(col, m[i][0]));
            hi = _mm512_xor_si512(hi, _mm512_gf2p8affine_epi64_epi8::<0>(col, m[i][1]));
        }
        core::array::from_fn(|h| _mm512_permutex2var_epi8(lo, index_vector(&PAIR_OUT[h]), hi))
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn fused(
        a_bits: &[u64],
        b_bits: &[u64],
        weights: &[u128],
        e: &[u128],
        acc: &mut [u128],
    ) {
        let zero = _mm512_setzero_si512();
        let mut sums = [[zero; 3]; 27];
        let unit = _mm512_set1_epi64(UNIT_BYTES_REVERSED);
        // SAFETY: the eight groups cover exactly the 64 weights.
        let matrices = core::array::from_fn(|i| unsafe {
            let p = weights.as_ptr().add(8 * i);
            let (a, b) = (load(p), load(p.add(4)));
            core::array::from_fn(|h| {
                let rows = _mm512_permutex2var_epi8(a, index_vector(&ROWS[h]), b);
                _mm512_gf2p8affine_epi64_epi8::<0>(unit, rows)
            })
        });

        let lanes = |bits: &[u64], g: usize| {
            // SAFETY: group g holds four suffixes of eight words each.
            let words =
                core::array::from_fn(|i| unsafe { load(bits.as_ptr().add(32 * g + 8 * i)) });
            let pairs = transpose4(words).map(|x| fold_column_pair(x, &matrices));
            [
                pairs[0][0],
                pairs[0][1],
                pairs[1][0],
                pairs[1][1],
                pairs[2][0],
                pairs[2][1],
                pairs[3][0],
                pairs[3][1],
            ]
        };
        // Hold a small tile of the first-coordinate extensions. Each grid
        // point then updates its wide sum only once per tile.
        const GROUPS_PER_TILE: usize = 4;
        let groups = e.len() / 4;
        let full = groups / GROUPS_PER_TILE * GROUPS_PER_TILE;
        let xor = |a, b| _mm512_xor_si512(a, b);
        for base in (0..full).step_by(GROUPS_PER_TILE) {
            let mut left = [[[zero; GROUPS_PER_TILE]; 4]; 3];
            let mut right = [[[zero; GROUPS_PER_TILE]; 4]; 3];
            for j in 0..GROUPS_PER_TILE {
                let g = base + j;

                let (av, bv) = (lanes(a_bits, g), lanes(b_bits, g));
                // SAFETY: each group supplies four equality weights.
                let t = unsafe { load(e.as_ptr().add(4 * g)) };
                let f = Fixed {
                    t,
                    shifted: reduce2(zero, t),
                };
                for k in 0..4 {
                    let (a0, a1) = (mul_fixed(f, av[2 * k]), mul_fixed(f, av[2 * k + 1]));
                    let (b0, b1) = (bv[2 * k], bv[2 * k + 1]);
                    left[0][k][j] = a0;
                    left[1][k][j] = a1;
                    left[2][k][j] = xor(a0, a1);
                    right[0][k][j] = b0;
                    right[1][k][j] = b1;
                    right[2][k][j] = xor(b0, b1);
                }
            }
            for x in 0..3 {
                for y in 0..3 {
                    let slot = x + 3 * y;
                    let mut part = [sums[slot], sums[slot + 9], sums[slot + 18]];
                    for j in 0..GROUPS_PER_TILE {
                        let at = |t: &[[[__m512i; GROUPS_PER_TILE]; 4]; 3], k: usize| match y {
                            0 => t[x][2 * k][j],
                            1 => t[x][2 * k + 1][j],
                            _ => xor(t[x][2 * k][j], t[x][2 * k + 1][j]),
                        };
                        let (a0, b0, a1, b1) =
                            (at(&left, 0), at(&right, 0), at(&left, 1), at(&right, 1));
                        for (out, (u, v)) in
                            part.iter_mut()
                                .zip([(a0, b0), (a1, b1), (xor(a0, a1), xor(b0, b1))])
                        {
                            let (lo, mid, hi) = product(u, v);
                            out[0] = xor(out[0], lo);
                            out[1] = xor(out[1], mid);
                            out[2] = xor(out[2], hi);
                        }
                    }
                    [sums[slot], sums[slot + 9], sums[slot + 18]] = part;
                }
            }
        }
        for g in full..groups {
            let (a, b) = (lanes(a_bits, g), lanes(b_bits, g));
            // SAFETY: g is within the complete four-suffix groups.
            let weight = unsafe { load(e.as_ptr().add(4 * g)) };
            accumulate_window3(&a, &b, weight, &mut sums);
        }
        for (z, acc) in acc.iter_mut().enumerate().take(27) {
            *acc ^= lane_sum(reduce3(sums[z][0], sums[z][1], sums[z][2]));
        }
    }

    // word_window3 ---------------------------------------------------------
    //
    // A tile is eight suffixes of eight words. Its 512 bytes are transposed
    // so that one qword holds one byte position of one corner word over the
    // eight suffixes. That qword, broadcast from memory, meets the matrices
    // of eight output bytes; the sixteen sums of a corner are then its eight
    // elements, low halves in one vector and high halves in another (slot
    // `s` is suffix `s`). The grid and the products work on those halves:
    // a carry-less multiplication takes the even or the odd slots, and the
    // middle part of a product comes from the sum of the halves.

    /// The matrices of 64 weights: vector `2 i + h` maps input byte `i` to
    /// the output bytes `8 h ..`.
    #[derive(Clone, Copy)]
    #[repr(C, align(64))]
    struct MatrixSet([u64; 128]);

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn matrix_set(weights: &[u128], scale: u128, set: &mut MatrixSet) {
        let (lo, hi) = (index_vector(&ROWS[0]), index_vector(&ROWS[1]));
        let unit = _mm512_set1_epi64(UNIT_BYTES_REVERSED);
        let f = fixed(scale);
        for i in 0..8 {
            // SAFETY: the weights are 64 elements; vectors `2 i, 2 i + 1`
            // are inside the set.
            unsafe {
                let p = weights.as_ptr().add(8 * i);
                let (a, b) = (mul_fixed(f, load(p)), mul_fixed(f, load(p.add(4))));
                for (h, idx) in [lo, hi].into_iter().enumerate() {
                    let rows = _mm512_permutex2var_epi8(a, idx, b);
                    let m = _mm512_gf2p8affine_epi64_epi8::<0>(unit, rows);
                    store(set.0.as_mut_ptr().add(16 * i + 8 * h), m);
                }
            }
        }
    }

    /// The eight suffixes at `p` bound with the matrices `m`: `out[h][c]`
    /// holds, for corner `c`, the low (`h = 0`) or high halves of its eight
    /// elements. The 64 words at `ahead` are prefetched, a line before each
    /// corner: sixteen requests at once (a tile of each table) fill the
    /// line buffers and stall the fold.
    ///
    /// # Safety
    /// `p` points to 64 readable words, and so does `ahead`.
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn fold_tile(
        p: *const u64,
        m: &MatrixSet,
        out: &mut [[__m512i; 8]; 2],
        ahead: Option<*const u64>,
    ) {
        // SAFETY: the caller guarantees the 64 words.
        let r: [__m512i; 8] = core::array::from_fn(|s| unsafe { load(p.add(8 * s)) });
        // Bytes of suffix pairs, then of four suffixes, then of all eight:
        // vector `4 h + 2 g + k`, lane `l`, qword `q` is byte
        // `4 g + 2 k + q` of corner `2 l + h` over the suffixes.
        let b = |x, y| (_mm512_unpacklo_epi8(x, y), _mm512_unpackhi_epi8(x, y));
        let w = |x, y| (_mm512_unpacklo_epi16(x, y), _mm512_unpackhi_epi16(x, y));
        let d = |x, y| (_mm512_unpacklo_epi32(x, y), _mm512_unpackhi_epi32(x, y));
        let (u0, u1, u2, u3) = (b(r[0], r[1]), b(r[2], r[3]), b(r[4], r[5]), b(r[6], r[7]));
        let (v00, v01) = (w(u0.0, u1.0), w(u0.1, u1.1));
        let (v10, v11) = (w(u2.0, u3.0), w(u2.1, u3.1));
        let t = [
            d(v00.0, v10.0),
            d(v00.1, v10.1),
            d(v01.0, v11.0),
            d(v01.1, v11.1),
        ];
        let mut columns = Line([0u64; 64]);
        for (hg, t) in t.into_iter().enumerate() {
            // SAFETY: vectors `2 hg, 2 hg + 1` are inside `columns`.
            unsafe {
                store(columns.0.as_mut_ptr().add(16 * hg), t.0);
                store(columns.0.as_mut_ptr().add(16 * hg + 8), t.1);
            }
        }
        let transpose = index_vector(&TRANSPOSE8);
        let x3 = |a, b, c| _mm512_ternarylogic_epi64::<0x96>(a, b, c);
        let columns = columns.0.as_ptr();
        let (matrices, out) = (m.0.as_ptr(), out.as_mut_ptr().cast::<__m512i>());
        // Byte `i` of corner `c` over the suffixes, broadcast from memory:
        // vector `4 (c % 2) + i / 2`, qword `2 (c / 2) + i % 2`. A broadcast
        // from memory runs on the load ports; the compiler would otherwise
        // rebuild it from registers with port-5 shuffles.
        macro_rules! byte {
            ($c:literal, $i:literal) => {{
                let x: __m512i;
                // SAFETY: the offset is inside the 64 words of `columns`.
                unsafe {
                    core::arch::asm!(
                        "vpbroadcastq {x}, qword ptr [{p} + {off}]",
                        x = out(zmm_reg) x,
                        p = in(reg) columns,
                        off = const 8 * (8 * (4 * ($c & 1) + ($i >> 1)) + 2 * ($c >> 1) + ($i & 1)),
                        options(pure, readonly, nostack, preserves_flags),
                    );
                }
                x
            }};
        }
        macro_rules! corner {
            ($c:literal) => {
                if let Some(q) = ahead {
                    // SAFETY: line `c` of the 64 words at `ahead`.
                    unsafe { _mm_prefetch::<_MM_HINT_T0>(q.add(8 * $c).cast()) };
                }
                let x = [
                    byte!($c, 0),
                    byte!($c, 1),
                    byte!($c, 2),
                    byte!($c, 3),
                    byte!($c, 4),
                    byte!($c, 5),
                    byte!($c, 6),
                    byte!($c, 7),
                ];
                for h in 0..2 {
                    // SAFETY: vector `2 i + h` is inside the set.
                    let term = |i: usize| unsafe {
                        _mm512_gf2p8affine_epi64_epi8::<0>(x[i], load(matrices.add(16 * i + 8 * h)))
                    };
                    let u = x3(term(0), term(1), term(2));
                    let v = x3(term(3), term(4), term(5));
                    let sum = _mm512_xor_si512(x3(u, v, term(6)), term(7));
                    // SAFETY: vector `8 h + c` is inside `out`.
                    unsafe { store(out.add(8 * h + $c), _mm512_permutexvar_epi8(transpose, sum)) };
                }
            };
        }
        corner!(0);
        corner!(1);
        corner!(2);
        corner!(3);
        corner!(4);
        corner!(5);
        corner!(6);
        corner!(7);
    }

    #[allow(clippy::too_many_arguments)]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) fn words3(
        a: &[u64],
        b: &[u64],
        weights: &[u128],
        e_slot: &[u128],
        e_a: &[u128],
        e_b: &[u128],
        e_hi: &[u128],
        acc: &mut [u128],
    ) {
        let zero = _mm512_setzero_si512();
        let (na, nb) = (e_a.len(), e_b.len());
        let mut sets_a = [MatrixSet([0; 128]); super::WORD_WINDOW_FACTORS.0];
        let mut sets_b = [MatrixSet([0; 128]); super::WORD_WINDOW_FACTORS.1];
        for (set, &e) in sets_a.iter_mut().zip(e_a) {
            matrix_set(weights, e, set);
        }
        for (set, &e) in sets_b.iter_mut().zip(e_b) {
            matrix_set(weights, e, set);
        }
        let tiles = na * nb;
        let mut batch = [[[[zero; 8]; 2]; 2]; BATCH];
        for (h, &eh) in e_hi.iter().enumerate() {
            // Point `z`, slots of parity `p`: the sums of the products of
            // the low halves, of the half sums and of the high halves.
            let mut sums = [[[zero; 3]; 2]; 27];
            let mut t = 0;
            while t < tiles {
                let n = if tiles - t < BATCH { tiles - t } else { BATCH };
                for (j, tile) in batch.iter_mut().enumerate().take(n) {
                    // SAFETY: tile `h tiles + t + j` is inside both streams.
                    unsafe {
                        let at = 64 * (h * tiles + t + j);
                        // The hardware prefetcher alone leaves the fold
                        // waiting on memory: each fold requests the tile
                        // `AHEAD` on.
                        let ahead = at + 64 * AHEAD;
                        let pf = ahead + 64 <= a.len();
                        fold_tile(
                            a.as_ptr().add(at),
                            &sets_a[(t + j) % na],
                            &mut tile[0],
                            pf.then(|| a.as_ptr().add(ahead)),
                        );
                        fold_tile(
                            b.as_ptr().add(at),
                            &sets_b[(t + j) / na],
                            &mut tile[1],
                            pf.then(|| b.as_ptr().add(ahead)),
                        );
                    }
                }
                let batch = &batch[..n];
                line::<0, 0>(batch, &mut sums);
                line::<1, 0>(batch, &mut sums);
                line::<2, 0>(batch, &mut sums);
                line::<0, 1>(batch, &mut sums);
                line::<1, 1>(batch, &mut sums);
                line::<2, 1>(batch, &mut sums);
                line::<0, 2>(batch, &mut sums);
                line::<1, 2>(batch, &mut sums);
                line::<2, 2>(batch, &mut sums);
                t += n;
            }
            add_sums(&sums, eh, e_slot, acc);
        }
    }

    /// The words of entry `c` of the eight suffixes at `p` into `columns`:
    /// lane `w` of row `s` is word `w`; transposed as in [`fold_tile`],
    /// with words for corners.
    ///
    /// # Safety
    /// `p` points to the 512 words of a tile, as in [`fold9_pair`].
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn columns9(p: *const u64, c: usize, columns: &mut Line<[u64; 64]>) {
        // SAFETY: the caller guarantees the 512 words.
        let r: [__m512i; 8] = core::array::from_fn(|s| unsafe { load(p.add(64 * s + 8 * c)) });
        let b = |x, y| (_mm512_unpacklo_epi8(x, y), _mm512_unpackhi_epi8(x, y));
        let w = |x, y| (_mm512_unpacklo_epi16(x, y), _mm512_unpackhi_epi16(x, y));
        let d = |x, y| (_mm512_unpacklo_epi32(x, y), _mm512_unpackhi_epi32(x, y));
        let (u0, u1, u2, u3) = (b(r[0], r[1]), b(r[2], r[3]), b(r[4], r[5]), b(r[6], r[7]));
        let (v00, v01) = (w(u0.0, u1.0), w(u0.1, u1.1));
        let (v10, v11) = (w(u2.0, u3.0), w(u2.1, u3.1));
        let t = [
            d(v00.0, v10.0),
            d(v00.1, v10.1),
            d(v01.0, v11.0),
            d(v01.1, v11.1),
        ];
        for (hg, t) in t.into_iter().enumerate() {
            // SAFETY: vectors `2 hg, 2 hg + 1` are inside `columns`.
            unsafe {
                store(columns.0.as_mut_ptr().add(16 * hg), t.0);
                store(columns.0.as_mut_ptr().add(16 * hg + 8), t.1);
            }
        }
    }

    /// The eight suffixes of a tile of each table of the stored pass bound
    /// with the matrix sets `m`, set `w` for word `w` of an entry:
    /// `out[t][h][c]` for table `t` as in [`fold_tile`]. The tables share
    /// the matrices: each is loaded once and meets the bytes of both. The
    /// tiles at `ahead` are prefetched, a line of each before each word of
    /// each entry: a tile is a page of each stream, the hardware prefetcher
    /// stops at pages, and requests issued together fill the line buffers.
    ///
    /// # Safety
    /// `p[t]` points to 512 readable words: word `w` of entry `c` of suffix
    /// `s` at `64 s + 8 c + w`; so does `ahead[t]`.
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn fold9_pair(
        p: [*const u64; 2],
        m: &[MatrixSet; 8],
        out: &mut Tile,
        ahead: Option<[*const u64; 2]>,
    ) {
        let transpose = index_vector(&TRANSPOSE8);
        let zero = _mm512_setzero_si512();
        let mut columns = [Line([0u64; 64]), Line([0u64; 64])];
        let matrices = m.as_ptr().cast::<u64>();
        for c in 0..8 {
            for (t, columns) in columns.iter_mut().enumerate() {
                // SAFETY: the caller guarantees the 512 words.
                unsafe { columns9(p[t], c, columns) };
            }
            let (ca, cb) = (columns[0].0.as_ptr(), columns[1].0.as_ptr());
            let (mut la, mut ha, mut lb, mut hb) = (zero, zero, zero, zero);
            // Word `w`: byte `i` over the suffixes of each table, broadcast
            // from memory (vector `4 (w % 2) + i / 2`, qword
            // `2 (w / 2) + i % 2` of its columns, see `fold_tile`), meets
            // vectors `2 i` and `2 i + 1` of set `w`, loaded once for both
            // tables; the terms are added to the halves two bytes at a
            // time. One block per word: as separate statements the compiler
            // computes every low half first and spills the broadcasts.
            macro_rules! word {
                ($w:literal) => {
                    if let Some(q) = ahead {
                        // SAFETY: line `8 c + w` of the 512 words of each
                        // tile at `ahead`.
                        unsafe {
                            _mm_prefetch::<_MM_HINT_T0>(q[0].add(64 * c + 8 * $w).cast());
                            _mm_prefetch::<_MM_HINT_T0>(q[1].add(64 * c + 8 * $w).cast());
                        }
                    }
                    // SAFETY: the offsets are inside the 64 words of each
                    // columns and inside set `w` of `m`.
                    unsafe {
                        let (_m0, _m1, _x0, _x1, _y0, _y1): (
                            __m512i,
                            __m512i,
                            __m512i,
                            __m512i,
                            __m512i,
                            __m512i,
                        );
                        let (_t0, _t1, _t2, _t3): (__m512i, __m512i, __m512i, __m512i);
                        core::arch::asm!(
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l0}]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l1}]",
                            "vpbroadcastq {x0}, qword ptr [{ca} + {b0}]",
                            "vpbroadcastq {x1}, qword ptr [{ca} + {b1}]",
                            "vpbroadcastq {y0}, qword ptr [{cb} + {b0}]",
                            "vpbroadcastq {y1}, qword ptr [{cb} + {b1}]",
                            "vgf2p8affineqb {t0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {t1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {t2}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {t3}, {y1}, {m1}, 0",
                            "vpternlogq {la}, {t0}, {t1}, 0x96",
                            "vpternlogq {lb}, {t2}, {t3}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l0} + 64]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l1} + 64]",
                            "vgf2p8affineqb {x0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {x1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {y0}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {y1}, {y1}, {m1}, 0",
                            "vpternlogq {ha}, {x0}, {x1}, 0x96",
                            "vpternlogq {hb}, {y0}, {y1}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l2}]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l3}]",
                            "vpbroadcastq {x0}, qword ptr [{ca} + {b2}]",
                            "vpbroadcastq {x1}, qword ptr [{ca} + {b3}]",
                            "vpbroadcastq {y0}, qword ptr [{cb} + {b2}]",
                            "vpbroadcastq {y1}, qword ptr [{cb} + {b3}]",
                            "vgf2p8affineqb {t0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {t1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {t2}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {t3}, {y1}, {m1}, 0",
                            "vpternlogq {la}, {t0}, {t1}, 0x96",
                            "vpternlogq {lb}, {t2}, {t3}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l2} + 64]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l3} + 64]",
                            "vgf2p8affineqb {x0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {x1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {y0}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {y1}, {y1}, {m1}, 0",
                            "vpternlogq {ha}, {x0}, {x1}, 0x96",
                            "vpternlogq {hb}, {y0}, {y1}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l4}]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l5}]",
                            "vpbroadcastq {x0}, qword ptr [{ca} + {b4}]",
                            "vpbroadcastq {x1}, qword ptr [{ca} + {b5}]",
                            "vpbroadcastq {y0}, qword ptr [{cb} + {b4}]",
                            "vpbroadcastq {y1}, qword ptr [{cb} + {b5}]",
                            "vgf2p8affineqb {t0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {t1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {t2}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {t3}, {y1}, {m1}, 0",
                            "vpternlogq {la}, {t0}, {t1}, 0x96",
                            "vpternlogq {lb}, {t2}, {t3}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l4} + 64]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l5} + 64]",
                            "vgf2p8affineqb {x0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {x1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {y0}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {y1}, {y1}, {m1}, 0",
                            "vpternlogq {ha}, {x0}, {x1}, 0x96",
                            "vpternlogq {hb}, {y0}, {y1}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l6}]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l7}]",
                            "vpbroadcastq {x0}, qword ptr [{ca} + {b6}]",
                            "vpbroadcastq {x1}, qword ptr [{ca} + {b7}]",
                            "vpbroadcastq {y0}, qword ptr [{cb} + {b6}]",
                            "vpbroadcastq {y1}, qword ptr [{cb} + {b7}]",
                            "vgf2p8affineqb {t0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {t1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {t2}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {t3}, {y1}, {m1}, 0",
                            "vpternlogq {la}, {t0}, {t1}, 0x96",
                            "vpternlogq {lb}, {t2}, {t3}, 0x96",
                            "vmovdqa64 {m0}, zmmword ptr [{m} + {l6} + 64]",
                            "vmovdqa64 {m1}, zmmword ptr [{m} + {l7} + 64]",
                            "vgf2p8affineqb {x0}, {x0}, {m0}, 0",
                            "vgf2p8affineqb {x1}, {x1}, {m1}, 0",
                            "vgf2p8affineqb {y0}, {y0}, {m0}, 0",
                            "vgf2p8affineqb {y1}, {y1}, {m1}, 0",
                            "vpternlogq {ha}, {x0}, {x1}, 0x96",
                            "vpternlogq {hb}, {y0}, {y1}, 0x96",
                            m0 = out(zmm_reg) _m0,
                            m1 = out(zmm_reg) _m1,
                            x0 = out(zmm_reg) _x0,
                            x1 = out(zmm_reg) _x1,
                            y0 = out(zmm_reg) _y0,
                            y1 = out(zmm_reg) _y1,
                            t0 = out(zmm_reg) _t0,
                            t1 = out(zmm_reg) _t1,
                            t2 = out(zmm_reg) _t2,
                            t3 = out(zmm_reg) _t3,
                            la = inout(zmm_reg) la,
                            ha = inout(zmm_reg) ha,
                            lb = inout(zmm_reg) lb,
                            hb = inout(zmm_reg) hb,
                            ca = in(reg) ca,
                            cb = in(reg) cb,
                            m = in(reg) matrices,
                            b0 = const 8 * (8 * (4 * ($w & 1) + 0) + 2 * ($w >> 1) + 0),
                            b1 = const 8 * (8 * (4 * ($w & 1) + 0) + 2 * ($w >> 1) + 1),
                            b2 = const 8 * (8 * (4 * ($w & 1) + 1) + 2 * ($w >> 1) + 0),
                            b3 = const 8 * (8 * (4 * ($w & 1) + 1) + 2 * ($w >> 1) + 1),
                            b4 = const 8 * (8 * (4 * ($w & 1) + 2) + 2 * ($w >> 1) + 0),
                            b5 = const 8 * (8 * (4 * ($w & 1) + 2) + 2 * ($w >> 1) + 1),
                            b6 = const 8 * (8 * (4 * ($w & 1) + 3) + 2 * ($w >> 1) + 0),
                            b7 = const 8 * (8 * (4 * ($w & 1) + 3) + 2 * ($w >> 1) + 1),
                            l0 = const 8 * (128 * $w + 0),
                            l1 = const 8 * (128 * $w + 16),
                            l2 = const 8 * (128 * $w + 32),
                            l3 = const 8 * (128 * $w + 48),
                            l4 = const 8 * (128 * $w + 64),
                            l5 = const 8 * (128 * $w + 80),
                            l6 = const 8 * (128 * $w + 96),
                            l7 = const 8 * (128 * $w + 112),
                            options(pure, readonly, nostack, preserves_flags),
                        );
                    }
                };
            }
            word!(0);
            word!(1);
            word!(2);
            word!(3);
            word!(4);
            word!(5);
            word!(6);
            word!(7);
            out[0][0][c] = _mm512_permutexvar_epi8(transpose, la);
            out[0][1][c] = _mm512_permutexvar_epi8(transpose, ha);
            out[1][0][c] = _mm512_permutexvar_epi8(transpose, lb);
            out[1][1][c] = _mm512_permutexvar_epi8(transpose, hb);
        }
    }

    /// The elements of halves `l`, `h` (slot `s` in qword `s`): slots
    /// `0, 2, 4, 6` and `1, 3, 5, 7`, one per lane.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn elements(l: __m512i, h: __m512i) -> [__m512i; 2] {
        [_mm512_unpacklo_epi64(l, h), _mm512_unpackhi_epi64(l, h)]
    }

    /// Writes a table of a tile (`t[h][c]`, slot `s` in qword `s`) to
    /// `dst` in entry order `8 s + c`, past the caches where `dst` is
    /// 64-byte aligned; returns the elements of each corner by slot parity.
    ///
    /// # Safety
    /// `dst` points to 64 writable elements.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    unsafe fn store_tile(t: &[[__m512i; 8]; 2], dst: *mut u128) -> [[__m512i; 2]; 8] {
        let e: [[__m512i; 2]; 8] = core::array::from_fn(|c| elements(t[0][c], t[1][c]));
        let aligned = (dst as usize).is_multiple_of(64);
        for parity in [0, 1] {
            for q in 0..2 {
                // Corners `4 q .. 4 q + 4`; lane `k` is slot `2 k + parity`.
                let g = |j: usize| e[4 * q + j][parity];
                let t0 = _mm512_shuffle_i64x2::<0x88>(g(0), g(1));
                let t1 = _mm512_shuffle_i64x2::<0xdd>(g(0), g(1));
                let t2 = _mm512_shuffle_i64x2::<0x88>(g(2), g(3));
                let t3 = _mm512_shuffle_i64x2::<0xdd>(g(2), g(3));
                let rows = [
                    _mm512_shuffle_i64x2::<0x88>(t0, t2),
                    _mm512_shuffle_i64x2::<0x88>(t1, t3),
                    _mm512_shuffle_i64x2::<0xdd>(t0, t2),
                    _mm512_shuffle_i64x2::<0xdd>(t1, t3),
                ];
                for (k, row) in rows.into_iter().enumerate() {
                    let s = 2 * k + parity;
                    // SAFETY: entries `8 s + 4 q .. + 4` are inside `dst`;
                    // with `aligned` the address is a multiple of 64.
                    unsafe {
                        let at = dst.add(8 * s + 4 * q);
                        if aligned {
                            _mm512_stream_si512(at.cast(), row);
                        } else {
                            store(at, row);
                        }
                    }
                }
            }
        }
        e
    }

    /// `t[.][c]` for every corner multiplied by `f`, from its elements `e`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn scale_tile(f: Fixed, e: &[[__m512i; 2]; 8], t: &mut [[__m512i; 8]; 2]) {
        for (c, e) in e.iter().enumerate() {
            let (even, odd) = (mul_fixed(f, e[0]), mul_fixed(f, e[1]));
            t[0][c] = _mm512_unpacklo_epi64(even, odd);
            t[1][c] = _mm512_unpackhi_epi64(even, odd);
        }
    }

    /// Body of [`super::word_window3_store`].
    ///
    /// # Safety
    /// The lengths are as that function checks, and the CPU has every
    /// target feature.
    #[allow(clippy::too_many_arguments)]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    pub(super) unsafe fn words3_store(
        a: &[u64],
        b: &[u64],
        weights: &[u128],
        prefix: &[u128],
        e_slot: &[u128],
        e_a: &[u128],
        e_b: &[u128],
        e_hi: &[u128],
        acc: &mut [u128],
        out_a: &mut [u128],
        out_b: &mut [u128],
    ) {
        let zero = _mm512_setzero_si512();
        let (na, nb) = (e_a.len(), e_b.len());
        let mut sets = [MatrixSet([0; 128]); 8];
        for (set, &d) in sets.iter_mut().zip(prefix) {
            matrix_set(weights, d, set);
        }
        let tiles = na * nb;
        let mut batch = [[[[zero; 8]; 2]; 2]; BATCH];
        for (h, &eh) in e_hi.iter().enumerate() {
            let mut sums = [[[zero; 3]; 2]; 27];
            let mut t = 0;
            while t < tiles {
                let n = if tiles - t < BATCH { tiles - t } else { BATCH };
                for (j, tile) in batch.iter_mut().enumerate().take(n) {
                    let k = h * tiles + t + j;
                    // SAFETY: tile `k` is inside both streams and outputs.
                    unsafe {
                        let ahead = 512 * (k + AHEAD);
                        let pf = ahead + 512 <= a.len();
                        fold9_pair(
                            [a.as_ptr().add(512 * k), b.as_ptr().add(512 * k)],
                            &sets,
                            tile,
                            pf.then(|| [a.as_ptr().add(ahead), b.as_ptr().add(ahead)]),
                        );
                        let ea = store_tile(&tile[0], out_a.as_mut_ptr().add(64 * k));
                        store_tile(&tile[1], out_b.as_mut_ptr().add(64 * k));
                        // Only the products carry the weight of the tile.
                        let f = fixed_product(e_a[(t + j) % na], e_b[(t + j) / na]);
                        scale_tile(f, &ea, &mut tile[0]);
                    }
                }
                let batch = &batch[..n];
                line::<0, 0>(batch, &mut sums);
                line::<1, 0>(batch, &mut sums);
                line::<2, 0>(batch, &mut sums);
                line::<0, 1>(batch, &mut sums);
                line::<1, 1>(batch, &mut sums);
                line::<2, 1>(batch, &mut sums);
                line::<0, 2>(batch, &mut sums);
                line::<1, 2>(batch, &mut sums);
                line::<2, 2>(batch, &mut sums);
                t += n;
            }
            add_sums(&sums, eh, e_slot, acc);
        }
        // The streamed lines are ordered before the stores that follow.
        // (Safe from Rust 1.90 on; the block is for 1.89.)
        #[allow(unused_unsafe)]
        // SAFETY: a fence accesses no memory.
        unsafe {
            _mm_sfence();
        }
    }

    /// `acc[z]` gains the sums of a block, slot `2 l + p` of parity `p` in
    /// lane `l`, weighted by `eh · e_slot[slot]`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn add_sums(sums: &[[[__m512i; 3]; 2]; 27], eh: u128, e_slot: &[u128], acc: &mut [u128]) {
        for p in 0..2 {
            let slots = Line([e_slot[p], e_slot[2 + p], e_slot[4 + p], e_slot[6 + p]]);
            // SAFETY: the line is 64 readable bytes.
            let lanes = mul4(splat(eh), unsafe { load(slots.0.as_ptr()) });
            for (z, acc) in acc.iter_mut().enumerate().take(27) {
                let [lo, mm, hi] = sums[z][p];
                let mid = _mm512_ternarylogic_epi64::<0x96>(mm, lo, hi);
                *acc ^= lane_sum(mul4(reduce3(lo, mid, hi), lanes));
            }
        }
    }

    /// The tiles whose corners are held before their products are taken.
    const BATCH: usize = 4;

    /// How many tiles ahead of the fold [`words3`] prefetches.
    const AHEAD: usize = 2;

    /// One bound tile: `[table][half][corner]`, slot `s` in qword `s`.
    type Tile = [[[__m512i; 8]; 2]; 2];

    /// The halves of one table of a tile at coordinate 0 equal to `x` and
    /// coordinates 1 and 2 at the grid digits `D1`, `D2` (2 for infinity).
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn point<const D1: usize, const D2: usize>(t: &[[__m512i; 8]; 2], x: usize) -> [__m512i; 2] {
        core::array::from_fn(|half| {
            let at = |c1: usize, c2: usize| t[half][x + 2 * c1 + 4 * c2];
            let over2 = |c1: usize| match D2 {
                0 => at(c1, 0),
                1 => at(c1, 1),
                _ => _mm512_xor_si512(at(c1, 0), at(c1, 1)),
            };
            match D1 {
                0 => over2(0),
                1 => over2(1),
                _ => _mm512_xor_si512(over2(0), over2(1)),
            }
        })
    }

    /// Adds the unreduced products of the even and of the odd slots:
    /// low halves, half sums, high halves.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn slot_products(acc: &mut [[__m512i; 3]; 2], a: [__m512i; 2], b: [__m512i; 2]) {
        let xor = |x, y| _mm512_xor_si512(x, y);
        let (am, bm) = (xor(a[0], a[1]), xor(b[0], b[1]));
        acc[0][0] = xor(acc[0][0], _mm512_clmulepi64_epi128::<0x00>(a[0], b[0]));
        acc[0][1] = xor(acc[0][1], _mm512_clmulepi64_epi128::<0x00>(am, bm));
        acc[0][2] = xor(acc[0][2], _mm512_clmulepi64_epi128::<0x00>(a[1], b[1]));
        acc[1][0] = xor(acc[1][0], _mm512_clmulepi64_epi128::<0x11>(a[0], b[0]));
        acc[1][1] = xor(acc[1][1], _mm512_clmulepi64_epi128::<0x11>(am, bm));
        acc[1][2] = xor(acc[1][2], _mm512_clmulepi64_epi128::<0x11>(a[1], b[1]));
    }

    /// [`slot_products`] for two tiles at once: each sum takes both
    /// products in one three-way XOR.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn pair_products(
        acc: &mut [[__m512i; 3]; 2],
        p: ([__m512i; 2], [__m512i; 2]),
        q: ([__m512i; 2], [__m512i; 2]),
    ) {
        let xor = |x, y| _mm512_xor_si512(x, y);
        let x3 = |a, b, c| _mm512_ternarylogic_epi64::<0x96>(a, b, c);
        let mid = |t: ([__m512i; 2], [__m512i; 2])| (xor(t.0[0], t.0[1]), xor(t.1[0], t.1[1]));
        let (pm, qm) = (mid(p), mid(q));
        macro_rules! add {
            ($imm:literal, $par:literal) => {
                acc[$par][0] = x3(
                    acc[$par][0],
                    _mm512_clmulepi64_epi128::<$imm>(p.0[0], p.1[0]),
                    _mm512_clmulepi64_epi128::<$imm>(q.0[0], q.1[0]),
                );
                acc[$par][1] = x3(
                    acc[$par][1],
                    _mm512_clmulepi64_epi128::<$imm>(pm.0, pm.1),
                    _mm512_clmulepi64_epi128::<$imm>(qm.0, qm.1),
                );
                acc[$par][2] = x3(
                    acc[$par][2],
                    _mm512_clmulepi64_epi128::<$imm>(p.0[1], p.1[1]),
                    _mm512_clmulepi64_epi128::<$imm>(q.0[1], q.1[1]),
                );
            };
        }
        add!(0x00, 0);
        add!(0x11, 1);
    }

    /// The three grid points with coordinates 1 and 2 at `D1`, `D2`, over
    /// a batch of tiles: their sums stay in registers for the batch.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn line<const D1: usize, const D2: usize>(tiles: &[Tile], sums: &mut [[[__m512i; 3]; 2]; 27]) {
        let xor2 = |x: [__m512i; 2], y: [__m512i; 2]| {
            [_mm512_xor_si512(x[0], y[0]), _mm512_xor_si512(x[1], y[1])]
        };
        let base = 3 * D1 + 9 * D2;
        let mut acc = [sums[base], sums[base + 1], sums[base + 2]];
        let points = |t: &Tile| {
            let (a0, b0) = (point::<D1, D2>(&t[0], 0), point::<D1, D2>(&t[1], 0));
            let (a1, b1) = (point::<D1, D2>(&t[0], 1), point::<D1, D2>(&t[1], 1));
            [(a0, b0), (a1, b1), (xor2(a0, a1), xor2(b0, b1))]
        };
        let (pairs, rest) = tiles.as_chunks::<2>();
        for pair in pairs {
            let (p, q) = (points(&pair[0]), points(&pair[1]));
            for x in 0..3 {
                pair_products(&mut acc[x], p[x], q[x]);
            }
        }
        for t in rest {
            let p = points(t);
            for x in 0..3 {
                slot_products(&mut acc[x], p[x].0, p[x].1);
            }
        }
        sums[base] = acc[0];
        sums[base + 1] = acc[1];
        sums[base + 2] = acc[2];
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn accumulate_window3(
        a: &[__m512i],
        b: &[__m512i],
        ev: __m512i,
        sums: &mut [[__m512i; 3]; 27],
    ) {
        let zero = _mm512_setzero_si512();
        let x = |p: __m512i, q: __m512i| _mm512_xor_si512(p, q);
        // Each lane's weight with its product by x^64: `reduce2(0, e)`.
        let f = Fixed {
            t: ev,
            shifted: reduce2(zero, ev),
        };
        // Coordinate 0: corners `2 k, 2 k + 1` to the values at 0, 1, inf.
        let mut da = [[zero; 3]; 4];
        let mut db = [[zero; 3]; 4];
        for k in 0..4 {
            let (a0, a1) = (mul_fixed(f, a[2 * k]), mul_fixed(f, a[2 * k + 1]));
            da[k] = [a0, a1, x(a0, a1)];
            db[k] = [b[2 * k], b[2 * k + 1], x(b[2 * k], b[2 * k + 1])];
        }
        for t1 in 0..3 {
            for t0 in 0..3 {
                // Coordinate 1 at `t1`, for coordinate 2 at 0 and 1.
                let at = |d: &[[__m512i; 3]; 4], c2: usize| match t1 {
                    0 => d[2 * c2][t0],
                    1 => d[2 * c2 + 1][t0],
                    _ => x(d[2 * c2][t0], d[2 * c2 + 1][t0]),
                };
                let (a0, a1, b0, b1) = (at(&da, 0), at(&da, 1), at(&db, 0), at(&db, 1));
                let pairs = [(a0, b0), (a1, b1), (x(a0, a1), x(b0, b1))];
                for (t2, (p, q)) in pairs.into_iter().enumerate() {
                    let z = t0 + 3 * t1 + 9 * t2;
                    let (l, m, h) = product(p, q);
                    sums[z][0] = x(sums[z][0], l);
                    sums[z][1] = x(sums[z][1], m);
                    sums[z][2] = x(sums[z][2], h);
                }
            }
        }
    }

    /// The window of three variables without the generic extension: the
    /// grid values are formed in registers, coordinate 0 first, and each
    /// is multiplied as soon as both tables' values at it are known.
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn window3(u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
        let zero = _mm512_setzero_si512();
        // Point `z`: the low, middle and high parts of its unreduced sum.
        let mut sums = [[zero; 3]; 27];
        let mut step = |u: *const u128, v: *const u128, e: *const u128| {
            let (mut a, mut b) = ([zero; 27], [zero; 27]);
            // SAFETY: the caller passes four suffixes of each.
            let ev = unsafe {
                suffix_lanes::<3>(u, &mut a);
                suffix_lanes::<3>(v, &mut b);
                load(e)
            };
            accumulate_window3(&a, &b, ev, &mut sums);
        };
        let full = e.len() / 4;
        for s in 0..full {
            let at = 32 * s;
            step(u[at..].as_ptr(), v[at..].as_ptr(), e[4 * s..].as_ptr());
        }
        let rest = e.len() - 4 * full;
        if rest > 0 {
            // A zero-padded copy: zero weights add nothing.
            let (mut pu, mut pv, mut pe) = ([0u128; 32], [0u128; 32], [0u128; 4]);
            let at = 32 * full;
            pu[..8 * rest].copy_from_slice(&u[at..]);
            pv[..8 * rest].copy_from_slice(&v[at..]);
            pe[..rest].copy_from_slice(&e[4 * full..]);
            step(pu.as_ptr(), pv.as_ptr(), pe.as_ptr());
        }
        for (z, acc) in acc.iter_mut().enumerate().take(27) {
            *acc ^= lane_sum(reduce3(sums[z][0], sums[z][1], sums[z][2]));
        }
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
    fn window<const W: usize>(u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
        let (n2, n3) = (1usize << W, [1, 3, 9, 27][W]);
        let zero = _mm512_setzero_si512();
        let mut sums = [[zero; 27]; 3];
        let mut step = |u: *const u128, v: *const u128, e: *const u128| {
            let (mut eu, mut vv) = ([zero; 27], [zero; 27]);
            // SAFETY: the caller passes four suffixes of each.
            let ev = unsafe {
                suffix_lanes::<W>(u, &mut eu);
                suffix_lanes::<W>(v, &mut vv);
                load(e)
            };
            for x in eu.iter_mut().take(n2) {
                *x = mul4(ev, *x);
            }
            extend(W, &mut eu, |x, y| _mm512_xor_si512(x, y));
            extend(W, &mut vv, |x, y| _mm512_xor_si512(x, y));
            for z in 0..n3 {
                let (l, m, h) = product(eu[z], vv[z]);
                sums[0][z] = _mm512_xor_si512(sums[0][z], l);
                sums[1][z] = _mm512_xor_si512(sums[1][z], m);
                sums[2][z] = _mm512_xor_si512(sums[2][z], h);
            }
        };
        let full = e.len() / 4;
        for s in 0..full {
            let at = 4 * s * n2;
            step(u[at..].as_ptr(), v[at..].as_ptr(), e[4 * s..].as_ptr());
        }
        let rest = e.len() - 4 * full;
        if rest > 0 {
            // A zero-padded copy: zero weights add nothing.
            let (mut pu, mut pv, mut pe) = ([0u128; 32], [0u128; 32], [0u128; 4]);
            let at = 4 * full * n2;
            pu[..rest * n2].copy_from_slice(&u[at..]);
            pv[..rest * n2].copy_from_slice(&v[at..]);
            pe[..rest].copy_from_slice(&e[4 * full..]);
            step(pu.as_ptr(), pv.as_ptr(), pe.as_ptr());
        }
        for (z, acc) in acc.iter_mut().enumerate().take(n3) {
            *acc ^= lane_sum(reduce3(sums[0][z], sums[1][z], sums[2][z]));
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::format;
    use std::vec;
    use std::vec::Vec;

    use super::*;
    use crate::ark_transforms::gf2_128::Element;

    /// The kernels, if this CPU has them. CI sets the variable where the
    /// runner has AVX-512 and VPCLMULQDQ (every such CPU also has GFNI and
    /// VBMI), so that the kernels cannot go untested there.
    fn cpu() -> Option<Kernels> {
        let cpu = Kernels::detect();
        assert!(
            cpu.is_some() || option_env!("ARK_REQUIRE_GF2_128_ZC_KERNEL").is_none(),
            "no GF(2^128) zero-check kernel was detected"
        );
        cpu
    }

    /// The reference product: shift and add.
    fn rmul(a: u128, b: u128) -> u128 {
        Element(a).mul(Element(b)).0
    }

    struct Rng(u64);

    impl Rng {
        fn word(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn element(&mut self) -> u128 {
            (self.word() as u128) << 64 | self.word() as u128
        }
        fn elements(&mut self, n: usize) -> Vec<u128> {
            (0..n).map(|_| self.element()).collect()
        }
        fn words(&mut self, n: usize) -> Vec<u64> {
            (0..n).map(|_| self.word()).collect()
        }
    }

    /// Values that exercise the corners of the reduction.
    fn corners() -> [u128; 8] {
        [
            0,
            1,
            2,
            1 << 63,
            1 << 64,
            1 << 127,
            u128::MAX,
            u64::MAX as u128,
        ]
    }

    #[test]
    fn arithmetic_equals_the_reference() {
        let mut rng = Rng(11);
        let mut values = corners().to_vec();
        values.extend(rng.elements(24));
        for &a in &values {
            for &b in &values {
                assert_eq!(mul(a, b), rmul(a, b), "{a:#x} * {b:#x}");
            }
        }
        for _ in 0..200 {
            let x = rng.word();
            let mut naive = 0u64;
            for r in 0..8 {
                for c in 0..8 {
                    naive |= ((x >> (8 * r + c)) & 1) << (8 * c + r);
                }
            }
            assert_eq!(transpose8(x), naive);
        }
    }

    #[test]
    fn extension_follows_the_rule() {
        let mut rng = Rng(12);
        for w in 1..=3usize {
            let mut values = [0u128; 27];
            let input = rng.elements(1 << w);
            values[..1 << w].copy_from_slice(&input);
            extend(w, &mut values, |x, y| x ^ y);
            for (z, got) in values.iter().enumerate().take(3usize.pow(w as u32)) {
                // Sum over the points of {0, 1}^w that agree with `z` where
                // `z` is 0 or 1.
                let digits: Vec<usize> = (0..w).map(|i| z / 3usize.pow(i as u32) % 3).collect();
                let want = (0..1usize << w)
                    .filter(|x| (0..w).all(|i| digits[i] == 2 || digits[i] == (x >> i) & 1))
                    .fold(0, |acc, x| acc ^ input[x]);
                assert_eq!(*got, want, "w = {w}, z = {z}");
            }
        }
    }

    // References, written from the formulas.

    fn fold_low_reference(words: &[u64], k: u32, weights: &[u128]) -> Vec<u128> {
        let bits = 1usize << k;
        (0..words.len() * 64 / bits)
            .map(|j| {
                (0..bits).fold(0, |acc, c| {
                    let i = j * bits + c;
                    if (words[i / 64] >> (i % 64)) & 1 == 1 {
                        acc ^ weights[c]
                    } else {
                        acc
                    }
                })
            })
            .collect()
    }

    fn fold_high_reference(rows: &[u64], cols_log: u32, weights: &[u128], out: &mut [u128]) {
        let per_row = 1usize << (cols_log - 6);
        for (row, w) in weights.iter().enumerate() {
            for (col, o) in out.iter_mut().enumerate() {
                if (rows[row * per_row + col / 64] >> (col % 64)) & 1 == 1 {
                    *o ^= w;
                }
            }
        }
    }

    fn eq_round_reference(
        a: &[u128],
        b: &[u128],
        e: &[u128],
        r: Option<u128>,
    ) -> (Vec<u128>, Vec<u128>, u128, u128) {
        let fold = |t: &[u128]| -> Vec<u128> {
            match r {
                Some(r) => t
                    .chunks(2)
                    .map(|p| rmul(Element(1).add(Element(r)).0, p[0]) ^ rmul(r, p[1]))
                    .collect(),
                None => t.to_vec(),
            }
        };
        let (a, b) = (fold(a), fold(b));
        let (mut g1, mut ginf) = (0, 0);
        for (k, &e) in e.iter().enumerate() {
            g1 ^= rmul(rmul(e, a[2 * k + 1]), b[2 * k + 1]);
            ginf ^= rmul(rmul(e, a[2 * k] ^ a[2 * k + 1]), b[2 * k] ^ b[2 * k + 1]);
        }
        (a, b, g1, ginf)
    }

    fn window_reference(w: u32, u: &[u128], v: &[u128], e: &[u128], acc: &mut [u128]) {
        let (w, n2) = (w as usize, 1usize << w);
        // The multilinear extension at a point of {0, 1, inf}^w: inf in a
        // coordinate takes the difference of the values at 1 and 0.
        let at = |t: &[u128], z: usize| -> u128 {
            let digits: Vec<usize> = (0..w).map(|i| z / 3usize.pow(i as u32) % 3).collect();
            (0..n2)
                .filter(|x| (0..w).all(|i| digits[i] == 2 || digits[i] == (x >> i) & 1))
                .fold(0, |acc, x| acc ^ t[x])
        };
        for (s, &e) in e.iter().enumerate() {
            let (us, vs) = (&u[s * n2..(s + 1) * n2], &v[s * n2..(s + 1) * n2]);
            for (z, acc) in acc.iter_mut().enumerate() {
                *acc ^= rmul(e, rmul(at(us, z), at(vs, z)));
            }
        }
    }

    /// Weights with some structure (zeros, ones, corners) and some random.
    fn weights(rng: &mut Rng, n: usize, round: usize) -> Vec<u128> {
        (0..n)
            .map(|i| match round {
                0 => corners()[i % 8],
                _ => rng.element(),
            })
            .collect()
    }

    #[test]
    fn fold_low_bits_equals_the_reference() {
        let mut rng = Rng(1);
        let cpu = cpu();
        for k in 6..=10u32 {
            for round in 0..2 {
                let w = weights(&mut rng, 1 << k, round);
                for windows in [0usize, 1, 7, 8, 9, 17, 33] {
                    let words = rng.words(windows << (k - 6));
                    let want = fold_low_reference(&words, k, &w);
                    let mut got = rng.elements(windows);
                    portable::fold_low_bits(&words, k, &w, &mut got);
                    assert_eq!(got, want, "portable, k = {k}, windows = {windows}");
                    let mut got = rng.elements(windows);
                    fold_low_bits(&words, k, &w, &mut got);
                    assert_eq!(got, want, "dispatch, k = {k}, windows = {windows}");
                    if let Some(cpu) = cpu {
                        let mut got = rng.elements(windows);
                        cpu.fold_low_bits(&words, k, &w, &mut got);
                        assert_eq!(got, want, "cpu, k = {k}, windows = {windows}");
                    }
                }
            }
        }
    }

    #[test]
    fn fold_high_bits_equals_the_reference() {
        let mut rng = Rng(2);
        let cpu = cpu();
        for cols_log in 7..=12u32 {
            for (round, height) in [0usize, 1, 7, 8, 9, 63, 600].into_iter().enumerate() {
                let w = weights(&mut rng, height, round % 2);
                let rows = rng.words(height << (cols_log - 6));
                let start = rng.elements(1 << cols_log);
                let mut want = start.clone();
                fold_high_reference(&rows, cols_log, &w, &mut want);
                let mut got = start.clone();
                portable::fold_high_bits(&rows, cols_log, &w, &mut got);
                assert_eq!(
                    got, want,
                    "portable, cols_log = {cols_log}, rows = {height}"
                );
                let mut got = start.clone();
                fold_high_bits(&rows, cols_log, &w, &mut got);
                assert_eq!(
                    got, want,
                    "dispatch, cols_log = {cols_log}, rows = {height}"
                );
                if let Some(cpu) = cpu {
                    let mut got = start.clone();
                    cpu.fold_high_bits(&rows, cols_log, &w, &mut got);
                    assert_eq!(got, want, "cpu, cols_log = {cols_log}, rows = {height}");
                }
            }
        }
    }

    #[test]
    fn fold_high_bits_planes_equals_the_reference() {
        let mut rng = Rng(5);
        let cpu = cpu();
        for cols_log in [7u32, 8, 9, 10, 12] {
            for (round, height) in [0usize, 5, 8, 136, 300].into_iter().enumerate() {
                let w = weights(&mut rng, height, round % 2);
                let rows = rng.words(height << (cols_log - 6));
                let start = rng.elements(1 << cols_log);
                let mut want = start.clone();
                fold_high_reference(&rows, cols_log, &w, &mut want);
                portable::to_planes(&mut want);
                let mut planes = start.clone();
                portable::to_planes(&mut planes);
                let mut got = planes.clone();
                portable::fold_high_bits_planes(&rows, cols_log, &w, &mut got);
                assert_eq!(
                    got, want,
                    "portable, cols_log = {cols_log}, rows = {height}"
                );
                let mut got = planes.clone();
                fold_high_bits_planes(&rows, cols_log, &w, &mut got);
                assert_eq!(
                    got, want,
                    "dispatch, cols_log = {cols_log}, rows = {height}"
                );
                if let Some(cpu) = cpu {
                    let mut got = planes.clone();
                    cpu.fold_high_bits_planes(&rows, cols_log, &w, &mut got);
                    assert_eq!(got, want, "cpu, cols_log = {cols_log}, rows = {height}");
                }
            }
        }
    }

    #[test]
    fn planes_are_the_documented_layout() {
        let mut rng = Rng(6);
        let x = rng.elements(256);
        let mut want = x.clone();
        portable::to_planes(&mut want);
        for (t, tile) in x.chunks(64).enumerate() {
            for (c, e) in tile.iter().enumerate() {
                for o in 0..16 {
                    let at = 64 * o + c;
                    let byte = (want[64 * t + at / 16] >> (8 * (at % 16))) as u8;
                    assert_eq!(
                        byte,
                        (e >> (8 * o)) as u8,
                        "tile {t}, element {c}, byte {o}"
                    );
                }
            }
        }
        let mut back = want.clone();
        portable::from_planes(&mut back);
        assert_eq!(back, x, "portable round trip");
        let mut got = x.clone();
        to_planes(&mut got);
        assert_eq!(got, want, "dispatch");
        from_planes(&mut got);
        assert_eq!(got, x, "dispatch round trip");
        if let Some(cpu) = cpu() {
            let mut got = x.clone();
            cpu.to_planes(&mut got);
            assert_eq!(got, want, "cpu");
            cpu.from_planes(&mut got);
            assert_eq!(got, x, "cpu round trip");
        }
    }

    /// One run of `eq_round_pass` on two tables.
    type Pass<'a> = dyn Fn(&mut [u128], &mut [u128]) -> (u128, u128) + 'a;

    #[test]
    fn eq_round_pass_equals_the_reference() {
        let mut rng = Rng(3);
        let cpu = cpu();
        let mut rs: Vec<Option<u128>> = std::vec![None];
        rs.extend(corners().map(Some));
        rs.push(Some(rng.element()));
        for r in rs {
            for pairs in [0usize, 1, 3, 4, 5, 8, 13, 32] {
                let len = if r.is_some() { 4 * pairs } else { 2 * pairs };
                let (a, b, e) = (rng.elements(len), rng.elements(len), rng.elements(pairs));
                let (fa, fb, g1, ginf) = eq_round_reference(&a, &b, &e, r);
                let check = |name: &str, run: &Pass<'_>| {
                    let (mut x, mut y) = (a.clone(), b.clone());
                    let sums = run(&mut x, &mut y);
                    assert_eq!(sums, (g1, ginf), "{name}, r = {r:?}, pairs = {pairs}");
                    // The folded half, and the untouched upper half.
                    assert_eq!(x[..fa.len()], fa[..], "{name}, r = {r:?}, pairs = {pairs}");
                    assert_eq!(y[..fb.len()], fb[..], "{name}, r = {r:?}, pairs = {pairs}");
                    assert_eq!(x[fa.len()..], a[fa.len()..], "{name}");
                    assert_eq!(y[fb.len()..], b[fb.len()..], "{name}");
                };
                check("portable", &|x, y| portable::eq_round_pass(x, y, &e, r));
                check("dispatch", &|x, y| eq_round_pass(x, y, &e, r));
                if let Some(cpu) = cpu {
                    check("cpu", &|x, y| cpu.eq_round_pass(x, y, &e, r));
                }
            }
        }
    }

    #[test]
    fn eq_round_into_equals_the_reference() {
        let mut rng = Rng(5);
        let cpu = cpu();
        let mut rs: Vec<u128> = corners().to_vec();
        rs.push(rng.element());
        for r in rs {
            for pairs in [0usize, 1, 3, 4, 5, 8, 13, 32] {
                let (a, b, e) = (
                    rng.elements(4 * pairs),
                    rng.elements(4 * pairs),
                    rng.elements(pairs),
                );
                let (fa, fb, g1, ginf) = eq_round_reference(&a, &b, &e, Some(r));
                let check = |name: &str, run: &Pass<'_>| {
                    let (mut x, mut y) = (std::vec![0u128; 2 * pairs], std::vec![0u128; 2 * pairs]);
                    assert_eq!(
                        run(&mut x, &mut y),
                        (g1, ginf),
                        "{name}, r = {r}, pairs = {pairs}"
                    );
                    assert_eq!(x, fa, "{name}, r = {r}, pairs = {pairs}");
                    assert_eq!(y, fb, "{name}, r = {r}, pairs = {pairs}");
                };
                check("portable", &|x, y| {
                    portable::eq_round_into(&a, &b, &e, r, x, y)
                });
                check("dispatch", &|x, y| eq_round_into(&a, &b, &e, r, x, y));
                if let Some(cpu) = cpu {
                    check("cpu", &|x, y| cpu.eq_round_into(&a, &b, &e, r, x, y));
                }
            }
        }
    }

    #[test]
    fn fold_values_equals_the_reference() {
        let mut rng = Rng(23);
        for k in 2..=6u32 {
            let weights = rng.elements(1 << k);
            for outs in [1usize, 4, 7, 33] {
                for short in [0usize, 1, 5] {
                    let len = (outs << k).saturating_sub(short);
                    let src = rng.elements(len);
                    let want: Vec<u128> = (0..outs)
                        .map(|j| {
                            (0..1usize << k)
                                .filter(|c| (j << k) + c < len)
                                .fold(0, |a, c| a ^ rmul(weights[c], src[(j << k) + c]))
                        })
                        .collect();
                    let mut got = std::vec![0u128; outs];
                    portable::fold_values(&src, k, &weights, &mut got);
                    assert_eq!(got, want, "portable k {k} outs {outs}");
                    got.fill(0);
                    fold_values(&src, k, &weights, &mut got);
                    assert_eq!(got, want, "dispatch k {k} outs {outs}");
                    if let Some(cpu) = cpu() {
                        got.fill(0);
                        cpu.fold_values(&src, k, &weights, &mut got);
                        assert_eq!(got, want, "cpu k {k} outs {outs}");
                    }
                }
            }
        }
    }

    #[test]
    fn store_values_copies() {
        let mut rng = Rng(29);
        let src = rng.elements(64);
        // Every start offset of `dst` in a line, every length up to past
        // several lines.
        for start in 0..4usize {
            for len in [0usize, 1, 3, 4, 5, 8, 13, 31, 60] {
                let s = &src[..len];
                let mut buf = std::vec![0u128; 68];
                portable::store_values(s, &mut buf[start..start + len]);
                assert_eq!(
                    &buf[start..start + len],
                    s,
                    "portable start {start} len {len}"
                );
                buf.fill(0);
                store_values(s, &mut buf[start..start + len]);
                assert_eq!(
                    &buf[start..start + len],
                    s,
                    "dispatch start {start} len {len}"
                );
                assert!(buf[..start]
                    .iter()
                    .chain(&buf[start + len..])
                    .all(|&x| x == 0));
                if let Some(cpu) = cpu() {
                    buf.fill(0);
                    cpu.store_values(s, &mut buf[start..start + len]);
                    assert_eq!(&buf[start..start + len], s, "cpu start {start} len {len}");
                    assert!(buf[..start]
                        .iter()
                        .chain(&buf[start + len..])
                        .all(|&x| x == 0));
                }
            }
        }
    }

    #[test]
    fn weighted_words_equal_separate_kernels() {
        let _cpu = cpu();
        let mut rng = Rng(8195);
        let weights = rng.elements(64);
        for n in [0, 1, 3, 4, 5, 13, 16, 21, 32] {
            let (a, b, e) = (rng.words(8 * n), rng.words(8 * n), rng.elements(n));
            let (u, v) = (
                fold_low_reference(&a, 6, &weights),
                fold_low_reference(&b, 6, &weights),
            );
            let mut reference = [0; 27];
            window_reference(3, &u, &v, &e, &mut reference);
            let mut out = rng.elements(27);
            let initial = out.clone();
            weighted_word_products(&a, &b, &weights, &e, &mut out);
            for i in 0..27 {
                assert_eq!(out[i], initial[i] ^ reference[i]);
            }
        }
    }
    #[test]
    fn window_products_equal_the_reference() {
        let mut rng = Rng(4);
        let cpu = cpu();
        for w in 1..=3u32 {
            for suffixes in [0usize, 1, 3, 4, 5, 9, 16] {
                let n = suffixes << w;
                let (u, v, e) = (rng.elements(n), rng.elements(n), rng.elements(suffixes));
                let start = rng.elements(3usize.pow(w));
                let mut want = start.clone();
                window_reference(w, &u, &v, &e, &mut want);
                let mut got = start.clone();
                portable::window_products(w, &u, &v, &e, &mut got);
                assert_eq!(got, want, "portable, w = {w}, suffixes = {suffixes}");
                let mut got = start.clone();
                window_products(w, &u, &v, &e, &mut got);
                assert_eq!(got, want, "dispatch, w = {w}, suffixes = {suffixes}");
                if let Some(cpu) = cpu {
                    let mut got = start.clone();
                    cpu.window_products(w, &u, &v, &e, &mut got);
                    assert_eq!(got, want, "cpu, w = {w}, suffixes = {suffixes}");
                }
            }
        }
    }

    #[test]
    fn word_window3_store_equals_the_portable_kernel() {
        let mut rng = Rng(0xbb67_ae85_84ca_a73b);
        let la = rng.elements(64);
        let prefix = rng.elements(8);
        let slot = rng.elements(8);
        for (na, nb, blocks) in [
            (1, 1, 1),
            (2, 3, 2),
            (4, 2, 3),
            (16, 1, 1),
            (1, 5, 2),
            (17, 1, 1),
        ] {
            let (ea, eb, eh) = (rng.elements(na), rng.elements(nb), rng.elements(blocks));
            let entries = 64 * na * nb * blocks;
            let (a, b) = (rng.words(8 * entries), rng.words(8 * entries));
            let start = rng.elements(27);
            // One element of slack: the outputs start 64-byte aligned or not.
            for skew in 0..2 {
                let (mut got, mut want) = (start.clone(), start.clone());
                let (mut ga, mut gb) = (vec![0u128; entries + 1], vec![0u128; entries + 1]);
                let (mut wa, mut wb) = (vec![0u128; entries], vec![0u128; entries]);
                word_window3_store(
                    &a,
                    &b,
                    &la,
                    &prefix,
                    &slot,
                    &ea,
                    &eb,
                    &eh,
                    &mut got,
                    &mut ga[skew..skew + entries],
                    &mut gb[skew..skew + entries],
                );
                portable::word_window3_store(
                    &a, &b, &la, &prefix, &slot, &ea, &eb, &eh, &mut want, &mut wa, &mut wb,
                );
                let what = format!("na {na} nb {nb} blocks {blocks} skew {skew}");
                assert_eq!(got, want, "{what}");
                assert_eq!(&ga[skew..skew + entries], &wa[..], "{what}");
                assert_eq!(&gb[skew..skew + entries], &wb[..], "{what}");
            }
            // The stored entries are the nine-bit folds, and the sums those
            // of the window products of the stored entries.
            let mut w = vec![0u128; 512];
            for p in 0..8 {
                for j in 0..64 {
                    w[64 * p + j] = rmul(la[j], prefix[p]);
                }
            }
            let (mut fa, mut fb) = (vec![0u128; entries], vec![0u128; entries]);
            portable::fold_low_bits(&a, 9, &w, &mut fa);
            portable::fold_low_bits(&b, 9, &w, &mut fb);
            let (mut sums, mut wa, mut wb) = (start.clone(), vec![0; entries], vec![0; entries]);
            portable::word_window3_store(
                &a, &b, &la, &prefix, &slot, &ea, &eb, &eh, &mut sums, &mut wa, &mut wb,
            );
            assert_eq!((&wa, &wb), (&fa, &fb));
            let block = 8 * na * nb;
            let e: Vec<u128> = (0..entries / 8)
                .map(|i| {
                    let (h, s) = (i / block, i % block);
                    let t = s / 8;
                    rmul(rmul(eh[h], slot[s % 8]), rmul(ea[t % na], eb[t / na]))
                })
                .collect();
            portable::window_products(3, &fa, &fb, &e, &mut sums);
            assert_eq!(sums, start);
        }
    }

    #[test]
    fn word_window3_equals_the_portable_kernel() {
        let mut rng = Rng(0x6a09_e667_f3bc_c908);
        let la = rng.elements(64);
        let slot = rng.elements(8);
        for (na, nb, blocks) in [(1, 1, 1), (2, 3, 2), (4, 2, 3), (16, 1, 1), (1, 5, 2)] {
            let (ea, eb, eh) = (rng.elements(na), rng.elements(nb), rng.elements(blocks));
            let n = 64 * na * nb * blocks;
            let (a, b) = (rng.words(n), rng.words(n));
            let start = rng.elements(27);
            let (mut got, mut want) = (start.clone(), start.clone());
            word_window3(&a, &b, &la, &slot, &ea, &eb, &eh, &mut got);
            portable::word_window3(&a, &b, &la, &slot, &ea, &eb, &eh, &mut want);
            assert_eq!(got, want, "na {na} nb {nb} blocks {blocks}");
            // Adding the same sums again, from the kernel that takes one
            // weight per suffix, gives the starting values back.
            let block = 8 * na * nb;
            let mut split = want.clone();
            for (h, &eh) in eh.iter().enumerate() {
                let e: Vec<u128> = (0..block)
                    .map(|s| {
                        let t = s / 8;
                        rmul(rmul(eh, slot[s % 8]), rmul(ea[t % na], eb[t / na]))
                    })
                    .collect();
                let at = 8 * block * h;
                let (a, b) = (&a[at..at + 8 * block], &b[at..at + 8 * block]);
                weighted_word_products(a, b, &la, &e, &mut split);
            }
            assert_eq!(split, start);
        }
    }

    #[test]
    #[should_panic(expected = "outside 6..=10")]
    fn fold_low_bits_rejects_a_small_window() {
        fold_low_bits(&[0; 1], 5, &[0; 32], &mut [0; 2]);
    }

    #[test]
    #[should_panic(expected = "e.len() != pairs")]
    fn eq_round_pass_rejects_a_short_e() {
        eq_round_pass(&mut [0; 8], &mut [0; 8], &[0; 3], None);
    }
}
