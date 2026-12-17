//! `Blendy` and `SmallValue` give exactly the messages, challenges and final
//! values of `Vsbw`, over a prime field and over GF(2^128).
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;

use ark_sc::{
    prove_step, verify_step, Blendy, Error, Order, Point, Product, Round, Small, SmallValue,
    Source, StepRule, Strategy, Vsbw,
};
use ark_transforms::gf2_128::Element;
use common::{mle, Rng, TestField, Toy, F61};

/// Tables in memory read as a source, in the order's entry order, zero past
/// each table's end. Fails with `Error::Source` after `fail_after` entries
/// (over all passes), or ends each pass after `short` entries.
struct VecSource<F> {
    tables: Vec<Vec<F>>,
    n: u32,
    order: Order,
    pos: usize,
    read: usize,
    fail_after: Option<usize>,
    short: Option<usize>,
}

impl<F: TestField> VecSource<F> {
    fn new(tables: Vec<Vec<F>>, n: u32, order: Order) -> Self {
        Self {
            tables,
            n,
            order,
            pos: 0,
            read: 0,
            fail_after: None,
            short: None,
        }
    }
}

fn reverse(p: usize, n: u32) -> usize {
    (0..n).fold(0, |acc, b| acc | ((p >> b & 1) << (n - 1 - b)))
}

impl<F: TestField> Source<F> for VecSource<F> {
    fn num_vars(&self) -> u32 {
        self.n
    }
    fn width(&self) -> usize {
        self.tables.len()
    }
    fn order(&self) -> Order {
        self.order
    }
    fn reset(&mut self) -> Result<(), Error> {
        self.pos = 0;
        Ok(())
    }
    fn next(&mut self, out: &mut [F]) -> Result<bool, Error> {
        if out.len() != self.tables.len() {
            return Err(Error::Length);
        }
        if self.fail_after == Some(self.read) {
            return Err(Error::Source);
        }
        let end = self.short.unwrap_or(1 << self.n);
        if self.pos >= end {
            return Ok(false);
        }
        let idx = match self.order {
            Order::LowFirst => self.pos,
            Order::HighFirst => reverse(self.pos, self.n),
        };
        for (o, t) in out.iter_mut().zip(&self.tables) {
            *o = t.get(idx).copied().unwrap_or(F::ZERO);
        }
        self.pos += 1;
        self.read += 1;
        Ok(true)
    }
}

/// Coefficient- and value-form rules of degree `d` (those the field allows).
fn rules<F: TestField>(rng: &mut Rng, d: usize) -> Vec<Round<F>> {
    let mut points = vec![
        Point::Finite(F::ZERO),
        Point::Finite(F::ONE),
        Point::Infinity,
    ];
    while points.len() < d + 1 {
        points.push(Point::Finite(F::random(rng)));
    }
    points.truncate(d + 1);
    let mut out = vec![
        Round::coefficients(d, None).unwrap(),
        Round::coefficients(d, Some(d)).unwrap(),
        Round::values(&points, Some(1)).unwrap(),
    ];
    for o in [0, 1] {
        if let Ok(r) = Round::coefficients(d, Some(o)) {
            out.push(r);
        }
    }
    out
}

struct Run<F> {
    msgs: Vec<Vec<F>>,
    chals: Vec<F>,
    values: Vec<F>,
}

/// Runs a prover against the verifier from `claim`; every round must be
/// accepted and the final claim must be the product of the final values.
fn run<F: TestField, P>(mut p: P, mut claim: F) -> Run<F>
where
    P: Strategy<F, Rule = Round<F>, Output = Vec<F>>,
{
    let (mut pt, mut vt) = (Toy::<F>::new(), Toy::<F>::new());
    let (mut msgs, mut chals) = (vec![], vec![]);
    for _ in 0..p.steps() {
        let rule = p.rule().clone();
        let mut buf = vec![F::ZERO; rule.message_len()];
        let c = prove_step(&mut p, &mut pt, &mut buf).unwrap();
        let (next, c2) = verify_step(&rule, &mut vt, claim, &buf).unwrap();
        assert_eq!(c, c2);
        claim = next;
        msgs.push(buf);
        chals.push(c);
    }
    let values = p.finish().unwrap();
    assert_eq!(claim, values.iter().fold(F::ONE, |a, v| a.mul(*v)));
    Run {
        msgs,
        chals,
        values,
    }
}

fn product_sum<F: TestField>(t: &[Vec<F>], n: u32) -> F {
    (0..1usize << n).fold(F::ZERO, |acc, x| {
        acc.add(
            t.iter()
                .fold(F::ONE, |p, ti| p.mul(ti.get(x).copied().unwrap_or(F::ZERO))),
        )
    })
}

fn point_of<F: TestField>(order: Order, chals: &[F]) -> Vec<F> {
    let mut p = chals.to_vec();
    if order == Order::HighFirst {
        p.reverse();
    }
    p
}

fn same<F: TestField>(a: &Run<F>, b: &Run<F>) {
    assert_eq!(a.msgs, b.msgs);
    assert_eq!(a.chals, b.chals);
    assert_eq!(a.values, b.values);
}

/// (n, table lengths): lengths below `2^n` are zero-padded.
const SHAPES: [(u32, &[usize]); 5] = [
    (5, &[32, 27, 20]),
    (6, &[64, 50]),
    (4, &[11]),
    (3, &[8, 8, 5, 3]),
    (1, &[2, 1]),
];

fn blendy_matches_vsbw<F: TestField>() {
    let mut rng = Rng(0xb1e7d);
    let mut cases = 0;
    for (n, lens) in SHAPES {
        let d = lens.len();
        for order in [Order::LowFirst, Order::HighFirst] {
            for rule in rules::<F>(&mut rng, d) {
                let t: Vec<Vec<F>> = lens
                    .iter()
                    .map(|&l| (0..l).map(|_| F::random(&mut rng)).collect())
                    .collect();
                let claim = product_sum(&t, n);
                let comp = Product::new(d).unwrap();
                let vsbw = run(
                    Vsbw::new(t.clone(), n, order, comp, rule.clone()).unwrap(),
                    claim,
                );
                let point = point_of(order, &vsbw.chals);
                for (ti, vi) in t.iter().zip(&vsbw.values) {
                    assert_eq!(mle(ti, n as usize, &point), *vi);
                }
                for k in [1, 2, 3, 4, 7] {
                    for memory in [0, d * 4, d * 8, d << n, usize::MAX] {
                        let src = VecSource::new(t.clone(), n, order);
                        let b = Blendy::new(src, order, comp, rule.clone(), k, memory).unwrap();
                        same(&run(b, claim), &vsbw);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert!(cases > 100);
}

#[test]
fn blendy_matches_vsbw_prime() {
    blendy_matches_vsbw::<F61>();
}

#[test]
fn blendy_matches_vsbw_gf2_128() {
    blendy_matches_vsbw::<Element>();
}

fn blendy_source_errors<F: TestField>() {
    let mut rng = Rng(77);
    let n = 5;
    let t: Vec<Vec<F>> = (0..2)
        .map(|_| (0..32).map(|_| F::random(&mut rng)).collect())
        .collect();
    let rule = Round::coefficients(2, None).unwrap();
    let comp = Product::new(2).unwrap();
    // A failure in the first pass, in a later stage's pass, in the switch
    // pass; and a pass that ends early.
    for (fail_after, short, memory) in [
        (Some(3), None, 0),
        (Some(40), None, 0),
        (Some(40), None, 2 * 8),
        (None, Some(31), 0),
        (None, Some(5), usize::MAX),
    ] {
        let mut src = VecSource::new(t.clone(), n, Order::LowFirst);
        src.fail_after = fail_after;
        src.short = short;
        let mut p = Blendy::new(src, Order::LowFirst, comp, rule.clone(), 2, memory).unwrap();
        let mut tr = Toy::<F>::new();
        let mut err = None;
        for _ in 0..p.steps() {
            let mut buf = vec![F::ZERO; 3];
            if let Err(e) = prove_step(&mut p, &mut tr, &mut buf) {
                err = Some(e);
                break;
            }
        }
        assert_eq!(err, Some(Error::Source));
    }
}

#[test]
fn blendy_source_errors_prime() {
    blendy_source_errors::<F61>();
}

#[test]
fn blendy_source_errors_gf2_128() {
    blendy_source_errors::<Element>();
}

#[test]
fn blendy_shapes_are_checked() {
    let t = vec![vec![F61(1); 8]; 2];
    let rule = Round::coefficients(2, None).unwrap();
    let comp = Product::new(2).unwrap();
    let new = |order, k, rule: Round<F61>, comp| {
        Blendy::new(
            VecSource::new(t.clone(), 3, Order::LowFirst),
            order,
            comp,
            rule,
            k,
            0,
        )
        .err()
    };
    assert_eq!(
        new(Order::HighFirst, 1, rule.clone(), comp),
        Some(Error::Shape)
    );
    assert_eq!(
        new(Order::LowFirst, 0, rule.clone(), comp),
        Some(Error::Shape)
    );
    assert_eq!(
        new(Order::LowFirst, 1, rule.clone(), Product::new(3).unwrap()),
        Some(Error::Shape)
    );
    assert_eq!(
        new(
            Order::LowFirst,
            1,
            Round::coefficients(3, None).unwrap(),
            comp
        ),
        Some(Error::Shape)
    );
    assert_eq!(
        new(Order::LowFirst, 1, rule.with_eq(F61(3)).unwrap(), comp),
        Some(Error::Shape)
    );
}

/// `u64` values in F61, sums of products in `u128`.
impl Small<F61> for u64 {
    type Acc = u128;
    const ZERO: Self = 0;
    fn acc_zero() -> u128 {
        0
    }
    fn acc_one() -> u128 {
        1
    }
    fn acc_mul(acc: u128, s: u64) -> u128 {
        acc * u128::from(s)
    }
    fn acc_add(a: u128, b: u128) -> u128 {
        a + b
    }
    fn acc_lift(acc: u128) -> F61 {
        F61((acc % ((1u128 << 61) - 1)) as u64)
    }
    fn lift(self) -> F61 {
        F61::small(self)
    }
}

/// An element of GF(2) in GF(2^128): AND and XOR.
#[derive(Clone, Copy, Debug)]
struct Bit(u8);

impl Small<Element> for Bit {
    type Acc = u8;
    const ZERO: Self = Bit(0);
    fn acc_zero() -> u8 {
        0
    }
    fn acc_one() -> u8 {
        1
    }
    fn acc_mul(acc: u8, s: Bit) -> u8 {
        acc & s.0
    }
    fn acc_add(a: u8, b: u8) -> u8 {
        a ^ b
    }
    fn acc_lift(acc: u8) -> Element {
        Element(u128::from(acc & 1))
    }
    fn lift(self) -> Element {
        Element(u128::from(self.0 & 1))
    }
}

fn small_value_matches_vsbw<F: TestField, S: Small<F>>(draw: impl Fn(&mut Rng) -> S) {
    let mut rng = Rng(0x5a11);
    for (n, lens) in SHAPES {
        let d = lens.len();
        for order in [Order::LowFirst, Order::HighFirst] {
            for rule in rules::<F>(&mut rng, d) {
                let small: Vec<Vec<S>> = lens
                    .iter()
                    .map(|&l| (0..l).map(|_| draw(&mut rng)).collect())
                    .collect();
                let lifted: Vec<Vec<F>> = small
                    .iter()
                    .map(|t| t.iter().map(|s| s.lift()).collect())
                    .collect();
                let claim = product_sum(&lifted, n);
                let comp = Product::new(d).unwrap();
                let vsbw = run(
                    Vsbw::new(lifted, n, order, comp, rule.clone()).unwrap(),
                    claim,
                );
                let refs: Vec<&[S]> = small.iter().map(Vec::as_slice).collect();
                let sv = SmallValue::new(&refs, n, order, comp, rule).unwrap();
                same(&run(sv, claim), &vsbw);
            }
        }
    }
}

#[test]
fn small_value_matches_vsbw_prime() {
    small_value_matches_vsbw::<F61, u64>(|rng| rng.next() & 0xffff);
}

#[test]
fn small_value_matches_vsbw_gf2_128() {
    small_value_matches_vsbw::<Element, Bit>(|rng| Bit((rng.next() & 1) as u8));
}

#[test]
fn small_value_shapes_are_checked() {
    let t: Vec<u64> = vec![1; 9];
    let comp = Product::new(1).unwrap();
    let rule = Round::<F61>::coefficients(1, None).unwrap();
    assert_eq!(
        SmallValue::new(&[&t[..]], 3, Order::LowFirst, comp, rule.clone()).err(),
        Some(Error::Length)
    );
    assert_eq!(
        SmallValue::new(&[&t[..4]], 0, Order::LowFirst, comp, rule.clone()).err(),
        Some(Error::Shape)
    );
    assert_eq!(
        SmallValue::new(&[&t[..4], &t[..4]], 2, Order::LowFirst, comp, rule).err(),
        Some(Error::Shape)
    );
}
