//! Butterflies of the additive transform over GF(2^128), four elements per
//! instruction.
//!
//! The field is polynomials over GF(2) modulo x^128 + x^7 + x^2 + x + 1. An
//! element is a `u128`: bit `i` is the coefficient of x^i.
//!
//! Backend: x86-64 with AVX-512F and VPCLMULQDQ. There is no portable
//! implementation here: [`Gf2_128::detect`] returns `None` on a CPU without
//! the instructions, and the caller uses its own portable code
//! (`ark-transforms`).
//!
//! One butterfly with multiplier `t` on a pair `(u, v)` is
//! `u <- u + t * v`, then `v <- u + v`, as in `ark_transforms::Subspace`.

use core::ops::Range;

/// x^128 modulo the field polynomial: x^7 + x^2 + x + 1.
#[cfg(any(target_arch = "x86_64", test))]
const FOLD: u64 = 0x87;

/// An element of the field, for a caller that has no type of its own.
///
/// It is a `u128` and nothing else in memory, so a slice of elements is a
/// slice of `u128` ([`Element::as_words`]), which is what the kernels take.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Element(pub u128);

impl Element {
    /// The sum, which is also the difference.
    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }

    /// The product, by shift and add: portable, and slow. The kernels are the
    /// fast multiplication.
    pub const fn mul(self, rhs: Self) -> Self {
        let (mut acc, mut a, mut i) = (0u128, self.0, 0);
        while i < 128 {
            if (rhs.0 >> i) & 1 == 1 {
                acc ^= a;
            }
            // `a * x`: the bit that leaves at the top comes back as `FOLD`.
            let carry = a >> 127;
            a = (a << 1) ^ (carry * 0x87);
            i += 1;
        }
        Self(acc)
    }

    /// The inverse, `None` for zero: the power 2^128 - 2.
    pub const fn inverse(self) -> Option<Self> {
        if self.0 == 0 {
            return None;
        }
        // The product of the squares `self^(2^i)` for i = 1..128.
        let (mut power, mut acc, mut i) = (self, Self(1), 1);
        while i < 128 {
            power = power.mul(power);
            acc = acc.mul(power);
            i += 1;
        }
        Some(acc)
    }

    /// The elements as the integers they are.
    #[inline]
    pub const fn as_words(elements: &[Self]) -> &[u128] {
        // SAFETY: `Element` is `repr(transparent)` over `u128`, so the two
        // slices have the same layout and every value of one is a value of
        // the other.
        unsafe { core::slice::from_raw_parts(elements.as_ptr().cast(), elements.len()) }
    }

    /// The elements as the integers they are.
    #[inline]
    pub fn as_words_mut(elements: &mut [Self]) -> &mut [u128] {
        // SAFETY: as in `as_words`; the borrow is exclusive.
        unsafe { core::slice::from_raw_parts_mut(elements.as_mut_ptr().cast(), elements.len()) }
    }
}

/// The field's addition, subtraction (the same as addition) and multiplication.
impl ark_interop::RingElement for Element {
    const ZERO: Self = Element(0);
    const ONE: Self = Element(1);

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Element::add(self, rhs)
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Element::add(self, rhs)
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Element::mul(self, rhs)
    }
}

impl ark_interop::FieldElement for Element {
    #[inline]
    fn inverse(self) -> Option<Self> {
        Element::inverse(self)
    }
}

/// `t * x^64` in the field.
const fn times_x64(t: u128) -> u128 {
    let high = t >> 64;
    (t << 64) ^ high ^ (high << 1) ^ (high << 2) ^ (high << 7)
}

/// A multiplier in the form the kernels use: `t` and `t * x^64`.
///
/// With both, a product `t * v` is four carry-less multiplications that land
/// in 192 bits, and one more folds the top 64 bits back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Multiplier {
    t: u128,
    shifted: u128,
}

impl Multiplier {
    /// Prepare `t`.
    pub const fn new(t: u128) -> Self {
        Self {
            t,
            shifted: times_x64(t),
        }
    }

    /// The multiplier itself.
    pub const fn value(self) -> u128 {
        self.t
    }
}

/// The fifteen multipliers of four consecutive layers on one block.
///
/// Order: the block's own multiplier, then the two of its halves, the four of
/// its quarters and the eight of its eighths, each from the first sub-block
/// to the last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourLayers([Multiplier; 15]);

impl FourLayers {
    /// Prepare the fifteen multipliers.
    pub fn new(multipliers: &[u128; 15]) -> Self {
        Self(multipliers.map(Multiplier::new))
    }
}

/// Proof that the CPU has the instructions; the kernels are its methods.
#[derive(Clone, Copy, Debug)]
pub struct Gf2_128(());

impl Gf2_128 {
    /// `None` if the CPU lacks the instructions, or if they were not enabled
    /// at compile time and the `std` feature (run-time detection) is off.
    #[inline]
    pub fn detect() -> Option<Self> {
        #[cfg(target_arch = "x86_64")]
        if backend::available() {
            return Some(Self(()));
        }
        None
    }

    /// `dst[i] <- dst[i] + scale * addend[i]`.
    ///
    /// # Panics
    /// If the lengths differ.
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn add_scaled(self, dst: &mut [u128], addend: &[u128], scale: Multiplier) {
        assert_eq!(dst.len(), addend.len());
        #[cfg(target_arch = "x86_64")]
        // SAFETY: a `Gf2_128` exists only if `available` returned true, so
        // the CPU has the features `add_scaled` is compiled for.
        unsafe {
            backend::add_scaled(dst, addend, scale);
        }
    }

    /// One butterfly on two rows: `top[i] <- top[i] + t * bottom[i]`, then
    /// `bottom[i] <- top[i] + bottom[i]`.
    ///
    /// # Panics
    /// If the lengths differ.
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn butterfly(self, top: &mut [u128], bottom: &mut [u128], t: Multiplier) {
        assert_eq!(top.len(), bottom.len());
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `add_scaled`.
        unsafe {
            backend::butterfly(top, bottom, t);
        }
    }

    /// `dst[k] <- sum over b < 16 of weights[b] * src[16 k + b]`.
    ///
    /// # Panics
    /// If `src` is not sixteen times as long as `dst`.
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub fn fold16(self, src: &[u128], dst: &mut [u128], weights: &[u128; 16]) {
        assert_eq!(src.len() / 16, dst.len());
        assert!(src.len().is_multiple_of(16));
        #[cfg(target_arch = "x86_64")]
        // SAFETY: as in `add_scaled`.
        unsafe {
            backend::fold16(src, dst, weights);
        }
    }

    /// Four consecutive layers on one block.
    ///
    /// `block` is `16 * sixteenth` rows of `lanes` elements. Row group `r`
    /// is the sixteen rows `i * sixteenth + r`; the four layers touch each
    /// row group on its own. This transforms the row groups in `groups`.
    ///
    /// # Panics
    /// If `lanes` is zero, `block` is not a whole number of sixteen equal
    /// rows of `lanes` elements, or `groups` reaches past `sixteenth`.
    #[inline]
    pub fn four_layers(
        self,
        block: &mut [u128],
        lanes: usize,
        multipliers: &FourLayers,
        groups: Range<usize>,
    ) {
        assert!(lanes != 0 && block.len().is_multiple_of(16 * lanes));
        let sixteenth = block.len() / (16 * lanes);
        assert!(groups.start <= groups.end && groups.end <= sixteenth);
        // SAFETY: `block` is exclusively borrowed and holds the
        // `16 * sixteenth * lanes` elements the call may touch.
        unsafe {
            self.four_layers_raw(block.as_mut_ptr(), sixteenth, lanes, multipliers, groups);
        }
    }

    /// [`four_layers`](Self::four_layers) through a pointer, so that several
    /// threads can transform disjoint row groups of one block.
    ///
    /// # Safety
    /// `block` points to `16 * sixteenth * lanes` initialized elements,
    /// `groups.end <= sixteenth`, and nothing else reads or writes the rows
    /// of the row groups in `groups` during the call.
    #[inline]
    #[allow(unused_variables, clippy::unused_self)]
    pub unsafe fn four_layers_raw(
        self,
        block: *mut u128,
        sixteenth: usize,
        lanes: usize,
        multipliers: &FourLayers,
        groups: Range<usize>,
    ) {
        #[cfg(target_arch = "x86_64")]
        // SAFETY: the CPU has the features, as in `add_scaled`; the caller
        // guarantees the memory.
        unsafe {
            backend::four_layers(block, sixteenth, lanes, multipliers, groups);
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod backend {
    use core::arch::x86_64::{
        __m512i, _mm256_castsi256_si128, _mm256_extracti128_si256, _mm256_xor_si256,
        _mm512_broadcast_i32x4, _mm512_castsi512_si256, _mm512_clmulepi64_epi128,
        _mm512_extracti64x4_epi64, _mm512_loadu_si512, _mm512_mask_storeu_epi64,
        _mm512_maskz_loadu_epi64, _mm512_maskz_unpacklo_epi64, _mm512_set_epi64,
        _mm512_setzero_si512, _mm512_storeu_si512, _mm512_ternarylogic_epi64, _mm512_xor_si512,
        _mm_loadu_si128, _mm_prefetch, _mm_storeu_si128, _mm_xor_si128, _MM_HINT_T0,
    };
    use core::ops::Range;

    use super::{FourLayers, Multiplier, FOLD};

    #[inline]
    pub(super) fn available() -> bool {
        #[cfg(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))]
        return true;
        #[cfg(all(
            feature = "std",
            not(all(target_feature = "avx512f", target_feature = "vpclmulqdq"))
        ))]
        return std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("vpclmulqdq");
        #[cfg(not(any(
            feature = "std",
            all(target_feature = "avx512f", target_feature = "vpclmulqdq")
        )))]
        false
    }

    /// A multiplier in every one of the four 128-bit lanes.
    #[derive(Clone, Copy)]
    struct Wide {
        t: __m512i,
        shifted: __m512i,
    }

    // The helpers below are `inline(always)` without `target_feature`, so
    // that they are compiled inside the kernels that call them, with those
    // kernels' features. Each is `unsafe` for that reason alone.

    /// # Safety
    /// Call only from a function compiled with AVX-512F.
    #[inline(always)]
    unsafe fn lanes4(values: [u128; 4]) -> __m512i {
        let [a, b, c, d] = values;
        // SAFETY: the caller has AVX-512F.
        unsafe {
            _mm512_set_epi64(
                (d >> 64) as i64,
                d as i64,
                (c >> 64) as i64,
                c as i64,
                (b >> 64) as i64,
                b as i64,
                (a >> 64) as i64,
                a as i64,
            )
        }
    }

    /// # Safety
    /// Call only from a function compiled with AVX-512F.
    #[inline(always)]
    unsafe fn wide(m: Multiplier) -> Wide {
        // SAFETY: the caller has AVX-512F.
        unsafe {
            Wide {
                t: lanes4([m.t; 4]),
                shifted: lanes4([m.shifted; 4]),
            }
        }
    }

    /// The four partial products of `t * v` in each lane: the product is
    /// `(l0 + l1) + (m0 + m1) * x^64` before reduction.
    ///
    /// # Safety
    /// Call only from a function compiled with AVX-512F and VPCLMULQDQ.
    #[inline(always)]
    unsafe fn products(w: Wide, v: __m512i) -> (__m512i, __m512i, __m512i, __m512i) {
        // SAFETY: the caller has the features.
        unsafe {
            // t * v = t * v.low + (t * x^64) * v.high.
            (
                _mm512_clmulepi64_epi128::<0x00>(w.t, v),
                _mm512_clmulepi64_epi128::<0x10>(w.shifted, v),
                _mm512_clmulepi64_epi128::<0x01>(w.t, v),
                _mm512_clmulepi64_epi128::<0x11>(w.shifted, v),
            )
        }
    }

    /// `low + middle * x^64`, reduced, in each lane.
    ///
    /// # Safety
    /// Call only from a function compiled with AVX-512F and VPCLMULQDQ.
    #[inline(always)]
    unsafe fn reduce(low: __m512i, middle: __m512i) -> __m512i {
        // SAFETY: the caller has the features.
        unsafe {
            let fold = lanes4([FOLD as u128; 4]);
            // The low half of `middle` moves up 64 bits; its high half is a
            // multiple of x^128 and comes back as a multiple of `FOLD`.
            let up = _mm512_maskz_unpacklo_epi64(0xaa, middle, middle);
            let back = _mm512_clmulepi64_epi128::<0x01>(middle, fold);
            _mm512_ternarylogic_epi64::<0x96>(low, up, back)
        }
    }

    /// `acc + t * v` in each lane.
    ///
    /// # Safety
    /// Call only from a function compiled with AVX-512F and VPCLMULQDQ.
    #[inline(always)]
    unsafe fn mul_add(acc: __m512i, w: Wide, v: __m512i) -> __m512i {
        // SAFETY: the caller has the features.
        unsafe {
            let (l0, l1, m0, m1) = products(w, v);
            reduce(
                _mm512_ternarylogic_epi64::<0x96>(acc, l0, l1),
                _mm512_xor_si512(m0, m1),
            )
        }
    }

    /// The mask selecting the first `elements` (at most 4) 128-bit lanes.
    #[inline]
    fn mask(elements: usize) -> u8 {
        ((1u16 << (2 * elements)) - 1) as u8
    }

    #[target_feature(enable = "avx512f,vpclmulqdq")]
    pub(super) fn add_scaled(dst: &mut [u128], addend: &[u128], scale: Multiplier) {
        // SAFETY: this function is compiled with the features.
        let w = unsafe { wide(scale) };
        let len = dst.len().min(addend.len());
        let (d, a) = (dst.as_mut_ptr(), addend.as_ptr());
        let mut i = 0;
        while i + 4 <= len {
            // SAFETY: elements `i..i + 4` are inside both slices.
            unsafe {
                let x = _mm512_loadu_si512(d.add(i).cast());
                let v = _mm512_loadu_si512(a.add(i).cast());
                _mm512_storeu_si512(d.add(i).cast(), mul_add(x, w, v));
            }
            i += 4;
        }
        if i < len {
            let k = mask(len - i);
            // SAFETY: the mask keeps the access to elements `i..len`, which
            // are inside both slices; masked-out elements are not touched.
            unsafe {
                let x = _mm512_maskz_loadu_epi64(k, d.add(i).cast());
                let v = _mm512_maskz_loadu_epi64(k, a.add(i).cast());
                _mm512_mask_storeu_epi64(d.add(i).cast(), k, mul_add(x, w, v));
            }
        }
    }

    #[target_feature(enable = "avx512f,vpclmulqdq")]
    pub(super) fn butterfly(top: &mut [u128], bottom: &mut [u128], t: Multiplier) {
        // SAFETY: this function is compiled with the features.
        let w = unsafe { wide(t) };
        let len = top.len().min(bottom.len());
        let (p, q) = (top.as_mut_ptr(), bottom.as_mut_ptr());
        let mut i = 0;
        while i + 4 <= len {
            // SAFETY: elements `i..i + 4` are inside both slices.
            unsafe {
                let v = _mm512_loadu_si512(q.add(i).cast());
                let u = mul_add(_mm512_loadu_si512(p.add(i).cast()), w, v);
                _mm512_storeu_si512(p.add(i).cast(), u);
                _mm512_storeu_si512(q.add(i).cast(), _mm512_xor_si512(u, v));
            }
            i += 4;
        }
        if i < len {
            let k = mask(len - i);
            // SAFETY: the mask keeps the access to elements `i..len`.
            unsafe {
                let v = _mm512_maskz_loadu_epi64(k, q.add(i).cast());
                let u = mul_add(_mm512_maskz_loadu_epi64(k, p.add(i).cast()), w, v);
                _mm512_mask_storeu_epi64(p.add(i).cast(), k, u);
                _mm512_mask_storeu_epi64(q.add(i).cast(), k, _mm512_xor_si512(u, v));
            }
        }
    }

    /// How far ahead of the element being read `fold16` prefetches, in
    /// elements (8 KiB).
    const FOLD16_AHEAD: usize = 512;

    #[target_feature(enable = "avx512f,vpclmulqdq")]
    pub(super) fn fold16(src: &[u128], dst: &mut [u128], weights: &[u128; 16]) {
        // Four weights per vector, one in each lane.
        let mut w = [Wide {
            t: _mm512_setzero_si512(),
            shifted: _mm512_setzero_si512(),
        }; 4];
        for (j, slot) in w.iter_mut().enumerate() {
            let m: [Multiplier; 4] = core::array::from_fn(|b| Multiplier::new(weights[4 * j + b]));
            // SAFETY: this function is compiled with the features.
            *slot = unsafe {
                Wide {
                    t: lanes4([m[0].t, m[1].t, m[2].t, m[3].t]),
                    shifted: lanes4([m[0].shifted, m[1].shifted, m[2].shifted, m[3].shifted]),
                }
            };
        }
        let count = dst.len().min(src.len() / 16);
        let (s, d) = (src.as_ptr(), dst.as_mut_ptr());
        for k in 0..count {
            // The source is read once, front to back, and is usually far
            // larger than the caches: ask for it this many elements ahead.
            // `wrapping_add`: a prefetch does not access memory.
            let ahead = s.wrapping_add(16 * k + FOLD16_AHEAD).cast::<i8>();
            let mut line = 0;
            while line < 4 {
                // SAFETY: a prefetch is a hint and accesses no memory, so any
                // address is allowed. (The call is safe from Rust 1.90 on;
                // the block is for 1.89.)
                #[allow(unused_unsafe)]
                unsafe {
                    _mm_prefetch::<_MM_HINT_T0>(ahead.wrapping_add(64 * line));
                }
                line += 1;
            }
            let mut low = _mm512_setzero_si512();
            let mut middle = _mm512_setzero_si512();
            for (j, w) in w.iter().enumerate() {
                // SAFETY: elements `16 k + 4 j .. + 4` are inside `src`.
                let v = unsafe { _mm512_loadu_si512(s.add(16 * k + 4 * j).cast()) };
                // SAFETY: this function is compiled with the features.
                let (l0, l1, m0, m1) = unsafe { products(*w, v) };
                low = _mm512_ternarylogic_epi64::<0x96>(low, l0, l1);
                middle = _mm512_ternarylogic_epi64::<0x96>(middle, m0, m1);
            }
            // Reduction is linear: reduce each lane, then add the lanes.
            // SAFETY: this function is compiled with the features.
            let lanes = unsafe { reduce(low, middle) };
            let half = _mm256_xor_si256(
                _mm512_castsi512_si256(lanes),
                _mm512_extracti64x4_epi64::<1>(lanes),
            );
            let sum = _mm_xor_si128(
                _mm256_castsi256_si128(half),
                _mm256_extracti128_si256::<1>(half),
            );
            // SAFETY: element `k` is inside `dst`.
            unsafe { _mm_storeu_si128(d.add(k).cast(), sum) };
        }
    }

    /// The four layers on sixteen vectors, one from each row of a row group.
    ///
    /// A product `t * v` is `low + middle * x^64` before reduction. A
    /// butterfly can add only `low` to its first input and keep `middle`
    /// *pending*: a row with pending part `p` stands for its value plus
    /// `p * x^64`. Both outputs of a butterfly have the same pending part,
    /// and pending parts add. A row needs its pending part brought in only
    /// before it is multiplied again or stored; a row that is next the first
    /// input of a butterfly passes it on. So each layer runs half of its
    /// butterflies with the part left pending and half with it brought in,
    /// and the last layer brings it in everywhere: 20 reductions for the 32
    /// products. Every sum of three values is one instruction.
    ///
    /// The multipliers are read from `w` where they are used, 16 bytes each,
    /// so that the loop around this keeps no table of its own on the stack.
    ///
    /// # Safety
    /// Call only from a function compiled with AVX-512F and VPCLMULQDQ.
    #[inline(always)]
    unsafe fn four(
        x: &mut [__m512i; 16],
        w: &[Multiplier; 15],
        mut store: impl FnMut(usize, __m512i),
    ) {
        // SAFETY: the caller has the features, which is all the intrinsics
        // in this block need; the two 16-byte loads read fields of `w`.
        unsafe {
            let fold = lanes4([FOLD as u128; 4]);
            // The four partial products of `w[$k]` and `v`: two for `low`,
            // two for `middle`.
            macro_rules! products {
                ($k:expr, $v:expr) => {{
                    let m: &Multiplier = &w[$k];
                    let t = _mm512_broadcast_i32x4(_mm_loadu_si128((&raw const m.t).cast()));
                    let s = _mm512_broadcast_i32x4(_mm_loadu_si128((&raw const m.shifted).cast()));
                    (
                        _mm512_clmulepi64_epi128::<0x00>(t, $v),
                        _mm512_clmulepi64_epi128::<0x10>(s, $v),
                        _mm512_clmulepi64_epi128::<0x01>(t, $v),
                        _mm512_clmulepi64_epi128::<0x11>(s, $v),
                    )
                }};
            }
            // A butterfly on rows `i` and `j` whose first input has `$p`
            // pending. The outputs' pending part is the value of the macro.
            macro_rules! pending {
                ($i:expr, $j:expr, $k:expr, $p:expr) => {{
                    let v = x[$j];
                    let (l0, l1, m0, m1) = products!($k, v);
                    let u = _mm512_ternarylogic_epi64::<0x96>(x[$i], l0, l1);
                    x[$i] = u;
                    x[$j] = _mm512_xor_si512(u, v);
                    _mm512_ternarylogic_epi64::<0x96>($p, m0, m1)
                }};
            }
            // The same butterfly with the pending part brought in:
            // `p * x^64` is the low half of `p` moved up 64 bits, plus the
            // high half, a multiple of x^128, as a multiple of `FOLD`.
            macro_rules! settled {
                ($i:expr, $j:expr, $k:expr, $p:expr) => {{
                    let v = x[$j];
                    let (l0, l1, m0, m1) = products!($k, v);
                    let p = _mm512_ternarylogic_epi64::<0x96>($p, m0, m1);
                    let up = _mm512_maskz_unpacklo_epi64(0xaa, p, p);
                    let back = _mm512_clmulepi64_epi128::<0x01>(p, fold);
                    let u = _mm512_ternarylogic_epi64::<0x96>(x[$i], l0, l1);
                    let u = _mm512_ternarylogic_epi64::<0x96>(u, up, back);
                    x[$i] = u;
                    x[$j] = _mm512_xor_si512(u, v);
                }};
            }
            let zero = _mm512_setzero_si512();

            // Layer 1: rows i and i + 8. Rows 4..8 and 12..16 are multiplied
            // in layer 2; rows i and i + 8 for i < 4 share `a[i]`.
            let mut a = [zero; 4];
            let mut i = 0;
            while i < 4 {
                a[i] = pending!(i, i + 8, 0, zero);
                settled!(i + 4, i + 12, 0, zero);
                i += 1;
            }

            // Layer 2: rows i and i + 4 in each half. Rows 2, 3 modulo 4 are
            // multiplied in layer 3; `b[h][i]` is shared by rows 8 h + i and
            // 8 h + i + 4.
            let mut b = [[zero; 2]; 2];
            let mut i = 0;
            while i < 2 {
                b[0][i] = pending!(i, i + 4, 1, a[i]);
                b[1][i] = pending!(i + 8, i + 12, 2, a[i]);
                settled!(i + 2, i + 6, 1, a[i + 2]);
                settled!(i + 10, i + 14, 2, a[i + 2]);
                i += 1;
            }

            // Layer 3: rows e and e + 2 in each quarter. The odd rows are
            // multiplied in layer 4; `c[q]` is shared by rows 4 q and
            // 4 q + 2.
            let mut c = [zero; 4];
            let mut q = 0;
            while q < 4 {
                c[q] = pending!(4 * q, 4 * q + 2, 3 + q, b[q / 2][0]);
                settled!(4 * q + 1, 4 * q + 3, 3 + q, b[q / 2][1]);
                q += 1;
            }

            // Layer 4: rows 2 e and 2 e + 1, which are stored next.
            let mut e = 0;
            while e < 8 {
                settled!(2 * e, 2 * e + 1, 7 + e, c[e / 2]);
                store(2 * e, x[2 * e]);
                store(2 * e + 1, x[2 * e + 1]);
                e += 1;
            }
        }
    }

    /// The order in which the sixteen rows of a step are loaded; they are
    /// stored from row 0 to row 15.
    ///
    /// In a large block the rows are a multiple of 4 KiB apart, so the
    /// sixteen cache lines of one step compete for one set of the first-level
    /// cache, which holds fewer (12 on the CPUs this was tuned on). The last
    /// four loads push out the first four. With this order the lines pushed
    /// out are those of rows 12 to 15, which are stored last, and every
    /// earlier store finds its line still in the cache.
    const LOAD_ORDER: [usize; 16] = [12, 13, 14, 15, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3];

    /// # Safety
    /// `base` points to `16 * sixteenth * lanes` initialized elements,
    /// `groups.end <= sixteenth`, and nothing else accesses the rows of the
    /// row groups in `groups` during the call.
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    pub(super) unsafe fn four_layers(
        base: *mut u128,
        sixteenth: usize,
        lanes: usize,
        multipliers: &FourLayers,
        groups: Range<usize>,
    ) {
        let w = &multipliers.0;
        let stride = sixteenth * lanes;
        let tail = mask(lanes % 4);
        for r in groups {
            // SAFETY: row `i * sixteenth + r` starts `i * stride + r * lanes`
            // elements into the block and is inside it.
            let row = |i: usize| unsafe { base.add(i * stride + r * lanes) };
            let mut c = 0;
            while c + 4 <= lanes {
                // SAFETY: elements `c..c + 4` of each of the sixteen rows are
                // inside the block, and the caller owns these rows.
                unsafe {
                    let mut x = [_mm512_setzero_si512(); 16];
                    let mut k = 0;
                    while k < 16 {
                        let i = LOAD_ORDER[k];
                        x[i] = _mm512_loadu_si512(row(i).add(c).cast());
                        k += 1;
                    }
                    // An opaque copy of the pointer, taken for each step:
                    // otherwise the compiler reads all multipliers once,
                    // before the loop, and keeps them as 28 vectors on the
                    // stack. Those 28 cache lines compete with the rows
                    // for the same cache sets; the table itself is 8.
                    four(&mut x, core::hint::black_box(w), |i, value| {
                        _mm512_storeu_si512(row(i).add(c).cast(), value);
                    });
                }
                c += 4;
            }
            if c < lanes {
                // SAFETY: the mask keeps the access to elements `c..lanes` of
                // each row.
                unsafe {
                    let mut x = [_mm512_setzero_si512(); 16];
                    let mut i = 0;
                    while i < 16 {
                        x[i] = _mm512_maskz_loadu_epi64(tail, row(i).add(c).cast());
                        i += 1;
                    }
                    // An opaque copy of the pointer, taken for each step:
                    // otherwise the compiler reads all multipliers once,
                    // before the loop, and keeps them as 28 vectors on the
                    // stack. Those 28 cache lines compete with the rows
                    // for the same cache sets; the table itself is 8.
                    four(&mut x, core::hint::black_box(w), |i, value| {
                        _mm512_mask_storeu_epi64(row(i).add(c).cast(), tail, value);
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::vec::Vec;

    use ark_interop::{FieldElement, RingElement};
    use ark_transforms::{Domain, Subspace};

    use super::*;

    /// The kernels, if this CPU has them. CI sets the variable where the
    /// runner has the instructions, so that the kernels cannot go untested
    /// there without the job failing.
    fn cpu() -> Option<Gf2_128> {
        let cpu = Gf2_128::detect();
        assert!(
            cpu.is_some() || option_env!("ARK_REQUIRE_GF2_128_KERNEL").is_none(),
            "no GF(2^128) kernel was detected"
        );
        cpu
    }

    /// Shift-and-add multiplication, the reference.
    fn mul(a: u128, b: u128) -> u128 {
        let (mut acc, mut a) = (0u128, a);
        for i in 0..128 {
            if b >> i & 1 == 1 {
                acc ^= a;
            }
            let carry = a >> 127;
            a = (a << 1) ^ (carry * FOLD as u128);
        }
        acc
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct El(u128);

    impl RingElement for El {
        const ZERO: Self = El(0);
        const ONE: Self = El(1);
        fn add(self, rhs: Self) -> Self {
            El(self.0 ^ rhs.0)
        }
        fn sub(self, rhs: Self) -> Self {
            El(self.0 ^ rhs.0)
        }
        fn mul(self, rhs: Self) -> Self {
            El(mul(self.0, rhs.0))
        }
    }

    impl FieldElement for El {
        fn inverse(self) -> Option<Self> {
            if self.0 == 0 {
                return None;
            }
            // a^(2^128 - 2): the product of a^(2^i) for i = 1..128.
            let (mut power, mut acc) = (self.0, 1u128);
            for _ in 1..128 {
                power = mul(power, power);
                acc = mul(acc, power);
            }
            Some(El(acc))
        }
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
    }

    /// Multipliers that exercise the corners of the reduction.
    fn multipliers(rng: &mut Rng) -> Vec<u128> {
        let mut out = std::vec![
            0,
            1,
            2,
            1 << 63,
            1 << 64,
            1 << 127,
            u128::MAX,
            u64::MAX as u128
        ];
        out.extend(rng.elements(8));
        out
    }

    #[test]
    fn element_arithmetic_equals_the_reference() {
        let mut rng = Rng(6);
        let values = multipliers(&mut rng);
        for &a in &values {
            for &b in &values {
                assert_eq!(Element(a).mul(Element(b)).0, mul(a, b));
            }
            match Element(a).inverse() {
                None => assert_eq!(a, 0),
                Some(inverse) => assert_eq!(mul(a, inverse.0), 1),
            }
        }
        let mut elements = [Element(1), Element(2)];
        Element::as_words_mut(&mut elements)[1] = 7;
        assert_eq!(Element::as_words(&elements), &[1, 7]);
    }

    #[test]
    fn times_x64_is_a_field_multiplication() {
        let mut rng = Rng(1);
        for t in multipliers(&mut rng) {
            assert_eq!(times_x64(t), mul(t, 1 << 64));
        }
    }

    #[test]
    fn slice_kernels_equal_the_reference() {
        let Some(cpu) = cpu() else { return };
        let mut rng = Rng(2);
        for t in multipliers(&mut rng) {
            for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 13, 64, 67] {
                let (a, b) = (rng.elements(len), rng.elements(len));

                let mut got = a.clone();
                cpu.add_scaled(&mut got, &b, Multiplier::new(t));
                let want: Vec<u128> = a.iter().zip(&b).map(|(x, y)| x ^ mul(t, *y)).collect();
                assert_eq!(got, want, "add_scaled, t = {t:#x}, len = {len}");

                let (mut top, mut bottom) = (a.clone(), b.clone());
                cpu.butterfly(&mut top, &mut bottom, Multiplier::new(t));
                let bottom_want: Vec<u128> = want.iter().zip(&b).map(|(u, v)| u ^ v).collect();
                assert_eq!(top, want, "butterfly top, t = {t:#x}, len = {len}");
                assert_eq!(
                    bottom, bottom_want,
                    "butterfly bottom, t = {t:#x}, len = {len}"
                );
            }
        }
    }

    #[test]
    fn fold16_equals_the_reference() {
        let Some(cpu) = cpu() else { return };
        let mut rng = Rng(3);
        for round in 0..4 {
            let mut weights = [0u128; 16];
            for (i, w) in weights.iter_mut().enumerate() {
                *w = if round == 0 {
                    [0, 1, u128::MAX, 1 << 127][i % 4]
                } else {
                    rng.element()
                };
            }
            for n in [0usize, 1, 3, 4, 5, 64, 257] {
                let src = rng.elements(16 * n);
                let mut got = rng.elements(n);
                cpu.fold16(&src, &mut got, &weights);
                let want: Vec<u128> = (0..n)
                    .map(|k| (0..16).fold(0, |acc, b| acc ^ mul(weights[b], src[16 * k + b])))
                    .collect();
                assert_eq!(got, want, "n = {n}");
            }
        }
    }

    /// The four layers one butterfly at a time.
    fn four_layers_reference(block: &mut [u128], lanes: usize, t: &[u128; 15]) {
        let rows = block.len() / lanes;
        let mut first = 0;
        for depth in 0..4 {
            let block_rows = rows >> depth;
            let half = block_rows / 2;
            for b in 0..1usize << depth {
                for r in 0..half {
                    for c in 0..lanes {
                        let low = (b * block_rows + r) * lanes + c;
                        let high = low + half * lanes;
                        let v = block[high];
                        block[low] ^= mul(t[first + b], v);
                        block[high] = block[low] ^ v;
                    }
                }
            }
            first += 1 << depth;
        }
    }

    #[test]
    fn four_layers_equal_the_reference() {
        let Some(cpu) = cpu() else { return };
        let mut rng = Rng(4);
        for round in 0..3 {
            let mut t = [0u128; 15];
            for (i, t) in t.iter_mut().enumerate() {
                *t = if round == 0 {
                    [0, 1, u128::MAX][i % 3]
                } else {
                    rng.element()
                };
            }
            let prepared = FourLayers::new(&t);
            for sixteenth in [1usize, 2, 5] {
                for lanes in [1usize, 2, 3, 4, 5, 16, 17, 32] {
                    let input = rng.elements(16 * sixteenth * lanes);
                    let mut want = input.clone();
                    four_layers_reference(&mut want, lanes, &t);

                    let mut got = input.clone();
                    cpu.four_layers(&mut got, lanes, &prepared, 0..sixteenth);
                    assert_eq!(got, want, "sixteenth = {sixteenth}, lanes = {lanes}");

                    // Row group by row group, through the pointer.
                    let mut got = input.clone();
                    for r in 0..sixteenth {
                        // SAFETY: `got` is the whole block and is not shared.
                        unsafe {
                            cpu.four_layers_raw(
                                got.as_mut_ptr(),
                                sixteenth,
                                lanes,
                                &prepared,
                                r..r + 1,
                            );
                        }
                    }
                    assert_eq!(got, want, "sixteenth = {sixteenth}, lanes = {lanes}");
                }
            }
        }
    }

    /// The whole transform of `ark_transforms::Subspace`, built from the
    /// kernels with the multipliers `Subspace::twiddle` returns.
    #[test]
    fn layers_from_the_kernels_equal_ark_transforms() {
        let Some(cpu) = cpu() else { return };
        let mut rng = Rng(5);
        for dimension in [4usize, 5, 8, 9] {
            let basis: Vec<El> = (0..dimension).map(|i| El(1 << i)).collect();
            let domain = Subspace::new(&basis).unwrap();
            // Depth 0 is the layer with one block, `Subspace`'s layer `dimension - 1`.
            let twiddle = |depth: usize, block: usize| {
                domain.twiddle(dimension - 1 - depth, block).unwrap().0
            };
            for lanes in [1usize, 3, 8] {
                let input = rng.elements(lanes << dimension);
                let mut want: Vec<El> = input.iter().map(|x| El(*x)).collect();
                domain.forward_rows(lanes, &mut want).unwrap();

                let mut got = input.clone();
                let mut layer = 0;
                // Four layers at a time while four remain, then one at a time.
                while layer + 4 <= dimension {
                    let cells = lanes << (dimension - layer);
                    for (b, block) in got.chunks_mut(cells).enumerate() {
                        let mut t = [0u128; 15];
                        let mut next = 0;
                        for depth in 0..4 {
                            for sub in 0..1usize << depth {
                                t[next] = twiddle(layer + depth, (b << depth) + sub);
                                next += 1;
                            }
                        }
                        let sixteenth = cells / lanes / 16;
                        cpu.four_layers(block, lanes, &FourLayers::new(&t), 0..sixteenth);
                    }
                    layer += 4;
                }
                while layer < dimension {
                    let cells = lanes << (dimension - layer);
                    for (b, block) in got.chunks_mut(cells).enumerate() {
                        let (top, bottom) = block.split_at_mut(cells / 2);
                        cpu.butterfly(top, bottom, Multiplier::new(twiddle(layer, b)));
                    }
                    layer += 1;
                }
                let want: Vec<u128> = want.iter().map(|x| x.0).collect();
                assert_eq!(got, want, "dimension = {dimension}, lanes = {lanes}");
            }
        }
    }
}
