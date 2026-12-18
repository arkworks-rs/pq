//! The zero-check kernels of `ark-hardware` for GF(2^128) (feature
//! `hardware`).

#[cfg(feature = "parallel")]
use alloc::{vec, vec::Vec};

use ark_hardware::ark_transforms::gf2_128::Element;
use ark_hardware::ark_transforms::gf2_128_zero_check as hw;

use crate::kernels::{Kernels, Portable};
use crate::window::pow3;

/// [`Kernels`] for GF(2^128) (`ark-hardware`'s [`Element`]) on the kernels
/// of `ark_hardware::ark_transforms::gf2_128_zero_check`: AVX-512 with GFNI
/// and VPCLMULQDQ where the CPU has them (detected at compile time, or at
/// run time with `ark-hardware`'s `std` feature), that crate's portable code
/// otherwise. A call outside the shapes those kernels take (a window `k`
/// outside `6 ..= 10`, lengths that are not exact) goes to [`Portable`].
/// The results are those of [`Portable`], bit for bit.
///
/// With the `parallel` feature a long call is split over rayon's threads.
#[derive(Clone, Copy, Debug, Default)]
pub struct Hw;

/// Below this many outputs (or pairs) a call runs on the calling thread.
#[cfg(feature = "parallel")]
const SPLIT: usize = 1 << 14;

/// The rows a worker of `fold_high_bits` claims at a time.
#[cfg(feature = "parallel")]
const TILE_ROWS: usize = 1024;

/// The elements of a chunk of the merge of `fold_high_bits` (a multiple of
/// 64, the tile of the plane layout).
#[cfg(feature = "parallel")]
const PLANE_CHUNK: usize = 1024;

/// A chunk length (a multiple of `unit`) that gives each thread a few
/// chunks of a run of `len`.
#[cfg(feature = "parallel")]
fn chunk(len: usize, unit: usize) -> usize {
    let parts = rayon::current_num_threads().max(1) * 4;
    let c = len.div_ceil(parts).max(SPLIT / 4);
    c.div_ceil(unit) * unit
}

impl Kernels<Element> for Hw {
    fn fold_low_bits(words: &[u64], k: u32, weights: &[Element], out: &mut [Element]) {
        let exact = (6..=10).contains(&k)
            && weights.len() == 1 << k
            && Some(words.len()) == out.len().checked_mul(1 << (k.saturating_sub(6)));
        if !exact {
            return <Portable as Kernels<Element>>::fold_low_bits(words, k, weights, out);
        }
        let w = Element::as_words(weights);
        #[cfg(feature = "parallel")]
        if out.len() >= 2 * SPLIT {
            use rayon::prelude::*;
            let per = 1usize << (k - 6);
            let c = chunk(out.len(), 1);
            out.par_chunks_mut(c)
                .zip(words.par_chunks(c * per))
                .for_each(|(o, x)| hw::fold_low_bits(x, k, w, Element::as_words_mut(o)));
            return;
        }
        hw::fold_low_bits(words, k, w, Element::as_words_mut(out));
    }

    fn fold_high_bits(words: &[u64], k_low: u32, weights_high: &[Element], out: &mut [Element]) {
        let exact = (7..usize::BITS - 1).contains(&k_low)
            && out.len() == 1 << k_low
            && Some(words.len()) == weights_high.len().checked_mul(1 << (k_low - 6));
        if !exact {
            return <Portable as Kernels<Element>>::fold_high_bits(words, k_low, weights_high, out);
        }
        let w = Element::as_words(weights_high);
        #[cfg(feature = "parallel")]
        let per_row = 1usize << (k_low - 6);
        #[cfg(feature = "parallel")]
        if weights_high.len() >= 64 && weights_high.len().saturating_mul(per_row) >= SPLIT {
            use core::sync::atomic::{AtomicUsize, Ordering};
            use rayon::prelude::*;
            // Each worker adds the tiles of rows it claims into its own sums,
            // kept in the plane layout; the sums are added and converted once
            // at the end.
            let height = weights_high.len();
            let tiles = height.div_ceil(TILE_ROWS);
            let next = AtomicUsize::new(0);
            let workers = rayon::current_num_threads().clamp(1, tiles);
            let parts: Vec<Vec<u128>> = (0..workers)
                .into_par_iter()
                .filter_map(|_| {
                    let mut planes: Option<Vec<u128>> = None;
                    loop {
                        let t = next.fetch_add(1, Ordering::Relaxed);
                        if t >= tiles {
                            break planes;
                        }
                        let rows = t * TILE_ROWS..((t + 1) * TILE_ROWS).min(height);
                        let sums = planes.get_or_insert_with(|| vec![0u128; out.len()]);
                        hw::fold_high_bits_planes(
                            &words[rows.start * per_row..rows.end * per_row],
                            k_low,
                            &w[rows],
                            sums,
                        );
                    }
                })
                .collect();
            Element::as_words_mut(out)
                .par_chunks_mut(PLANE_CHUNK)
                .enumerate()
                .for_each(|(i, o)| {
                    o.fill(0);
                    for part in &parts {
                        for (a, b) in o.iter_mut().zip(&part[i * PLANE_CHUNK..]) {
                            *a ^= *b;
                        }
                    }
                    hw::from_planes(o);
                });
            return;
        }
        let o = Element::as_words_mut(out);
        o.fill(0);
        hw::fold_high_bits(words, k_low, w, o);
    }

    fn eq_round_pass(
        a: &mut [Element],
        b: &mut [Element],
        e: &[Element],
        r_prev: Option<Element>,
    ) -> (Element, Element) {
        let f = if r_prev.is_some() { 4 } else { 2 };
        if Some(a.len()) != e.len().checked_mul(f) || b.len() != a.len() {
            return <Portable as Kernels<Element>>::eq_round_pass(a, b, e, r_prev);
        }
        let ew = Element::as_words(e);
        #[cfg(feature = "parallel")]
        if r_prev.is_none() && e.len() >= 2 * SPLIT {
            // Without a binding nothing is written: the chunks are independent.
            use rayon::prelude::*;
            let c = chunk(e.len(), 1);
            let (g1, ginf) = Element::as_words_mut(a)
                .par_chunks_mut(2 * c)
                .zip(Element::as_words_mut(b).par_chunks_mut(2 * c))
                .zip(ew.par_chunks(c))
                .map(|((x, y), ec)| hw::eq_round_pass(x, y, ec, None))
                .reduce(|| (0, 0), |x, y| (x.0 ^ y.0, x.1 ^ y.1));
            return (Element(g1), Element(ginf));
        }
        let (g1, ginf) = hw::eq_round_pass(
            Element::as_words_mut(a),
            Element::as_words_mut(b),
            ew,
            r_prev.map(|r| r.0),
        );
        (Element(g1), Element(ginf))
    }

    fn eq_round_into(
        a: &[Element],
        b: &[Element],
        e: &[Element],
        r: Element,
        out_a: &mut [Element],
        out_b: &mut [Element],
    ) -> (Element, Element) {
        let m = e.len();
        let exact = Some(a.len()) == m.checked_mul(4)
            && b.len() == a.len()
            && out_a.len() == 2 * m
            && out_b.len() == 2 * m;
        if !exact {
            return <Portable as Kernels<Element>>::eq_round_into(a, b, e, r, out_a, out_b);
        }
        let (aw, bw, ew) = (
            Element::as_words(a),
            Element::as_words(b),
            Element::as_words(e),
        );
        let (oa, ob) = (Element::as_words_mut(out_a), Element::as_words_mut(out_b));
        #[cfg(feature = "parallel")]
        if m >= 2 * SPLIT {
            use rayon::prelude::*;
            let c = chunk(m, 1);
            let (g1, ginf) = oa
                .par_chunks_mut(2 * c)
                .zip(ob.par_chunks_mut(2 * c))
                .zip(aw.par_chunks(4 * c).zip(bw.par_chunks(4 * c)))
                .zip(ew.par_chunks(c))
                .map(|(((xa, xb), (ac, bc)), ec)| hw::eq_round_into(ac, bc, ec, r.0, xa, xb))
                .reduce(|| (0, 0), |x, y| (x.0 ^ y.0, x.1 ^ y.1));
            return (Element(g1), Element(ginf));
        }
        let (g1, ginf) = hw::eq_round_into(aw, bw, ew, r.0, oa, ob);
        (Element(g1), Element(ginf))
    }

    fn fold_values(src: &[Element], k: u32, weights: &[Element], out: &mut [Element]) {
        let exact = (2..=6).contains(&k)
            && weights.len() == 1 << k
            && src.len() <= out.len().saturating_mul(1 << k);
        if !exact {
            return <Portable as Kernels<Element>>::fold_values(src, k, weights, out);
        }
        hw::fold_values(
            Element::as_words(src),
            k,
            Element::as_words(weights),
            Element::as_words_mut(out),
        );
    }

    fn store_values(src: &[Element], dst: &mut [Element]) {
        if src.len() != dst.len() {
            return <Portable as Kernels<Element>>::store_values(src, dst);
        }
        hw::store_values(Element::as_words(src), Element::as_words_mut(dst));
    }

    fn weighted_word_products(
        a: &[u64],
        b: &[u64],
        weights: &[Element; 64],
        e: &[Element],
        acc: &mut [Element],
    ) {
        hw::weighted_word_products(
            a,
            b,
            Element::as_words(weights),
            Element::as_words(e),
            Element::as_words_mut(acc),
        );
    }

    fn word_window3(
        a: &[u64],
        b: &[u64],
        weights: &[Element; 64],
        e_slot: &[Element; 8],
        e_a: &[Element],
        e_b: &[Element],
        e_hi: &[Element],
        acc: &mut [Element],
    ) {
        let words = 8 * e_a.len() * e_b.len() * 8 * e_hi.len();
        if acc.len() != 27 || a.len() != words || b.len() != words {
            return <Portable as Kernels<Element>>::word_window3(
                a, b, weights, e_slot, e_a, e_b, e_hi, acc,
            );
        }
        hw::word_window3(
            a,
            b,
            Element::as_words(weights),
            Element::as_words(e_slot),
            Element::as_words(e_a),
            Element::as_words(e_b),
            Element::as_words(e_hi),
            Element::as_words_mut(acc),
        );
    }

    fn word_window3_store(
        a: &[u64],
        b: &[u64],
        weights: &[Element; 64],
        prefix: &[Element; 8],
        e_slot: &[Element; 8],
        e_a: &[Element],
        e_b: &[Element],
        e_hi: &[Element],
        acc: &mut [Element],
        out_a: &mut [Element],
        out_b: &mut [Element],
    ) {
        let entries = 64 * e_a.len() * e_b.len() * e_hi.len();
        if acc.len() != 27
            || a.len() != 8 * entries
            || b.len() != 8 * entries
            || out_a.len() != entries
            || out_b.len() != entries
        {
            return <Portable as Kernels<Element>>::word_window3_store(
                a, b, weights, prefix, e_slot, e_a, e_b, e_hi, acc, out_a, out_b,
            );
        }
        hw::word_window3_store(
            a,
            b,
            Element::as_words(weights),
            Element::as_words(prefix),
            Element::as_words(e_slot),
            Element::as_words(e_a),
            Element::as_words(e_b),
            Element::as_words(e_hi),
            Element::as_words_mut(acc),
            Element::as_words_mut(out_a),
            Element::as_words_mut(out_b),
        );
    }

    fn window_products(w: u32, u: &[Element], v: &[Element], e: &[Element], acc: &mut [Element]) {
        let exact = (1..=3).contains(&w)
            && Some(u.len()) == e.len().checked_mul(1 << w)
            && v.len() == u.len()
            && acc.len() == pow3(w);
        if !exact {
            return <Portable as Kernels<Element>>::window_products(w, u, v, e, acc);
        }
        hw::window_products(
            w,
            Element::as_words(u),
            Element::as_words(v),
            Element::as_words(e),
            Element::as_words_mut(acc),
        );
    }
}
