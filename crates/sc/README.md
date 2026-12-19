# ark-sc

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. There is no `HUMANS.md` for this crate yet.

Sumcheck as a sequence of reduction steps. One step: the prover sends a
message, the verifier samples a challenge, the claim is replaced by a new
one. A sumcheck is a run of steps whose rules may differ (a univariate skip,
then Boolean rounds, for example). The crate gives the rules, a verifier
step, a prover step and provers; the caller owns the loop.

Use it when you need a sumcheck verifier or prover over your own field,
characteristic 2 included, with your own transcript, possibly masked for
zero knowledge.

**Do not use it** for a step whose next claim is not linear in the message
(every rule here is linear), or if you want one call that proves a whole
sumcheck including the final oracle check: the crate never does that check
and never owns the loop.

## The pieces

| Piece | Trait or type | Who supplies it |
|---|---|---|
| The field | `RingElement`, `FieldElement` from [`ark-interop`](https://github.com/arkworks-rs/pq/blob/main/crates/interop/README.md): depend on it directly | you |
| Fiat–Shamir | `Transcript` | you |
| The rule of one step: message layout, challenge, next claim as a linear form | `StepRule`; `Round` implements it | the crate, or you |
| The value a claim holds | `Claim`: `F` itself, or `Affine` (linear in hidden pads) | the crate, or you |
| The prover's tables and how it computes messages | `Strategy`; `Vsbw`, `EqFactored`, `Blendy`, `SmallValue`, `ZeroCheck` implement it | the crate, or you |
| What is summed | `Composition`; `Product`, `MulSub` implement it | the crate, or you |
| A table read in bulk and bound by weights (zero-check input) | `Table`; `Values`, `Smalls`, `Bits` implement it | the crate, or you (your own layout) |
| The zero-check's inner loops | `Kernels`; `Portable` and, with feature `hardware`, `Hw` (GF(2^128) on AVX-512) implement it | the crate, or you (a faster field) |
| The loop, phases, commitments, pads, the final check | none | you |

Bind the statement (circuit, public inputs, commitment roots) into the
transcript before the first step. The core absorbs each message, and nothing
else, before sampling that step's challenge.

## Example

```rust
use ark_interop::{FieldElement, RingElement};
use ark_sc::{
    prove_step, verify_step, Error, Order, Product, Round, StepRule, Strategy, Transcript, Vsbw,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct F97(u32);
impl RingElement for F97 {
    const ZERO: Self = F97(0);
    const ONE: Self = F97(1);
    fn add(self, rhs: Self) -> Self { F97((self.0 + rhs.0) % 97) }
    fn sub(self, rhs: Self) -> Self { F97((self.0 + 97 - rhs.0) % 97) }
    fn mul(self, rhs: Self) -> Self { F97(self.0 * rhs.0 % 97) }
}
impl FieldElement for F97 {
    fn inverse(self) -> Option<Self> { (1..97).map(F97).find(|x| self.mul(*x) == F97::ONE) }
}

/// Not a hash; use a real sponge.
struct Toy(F97);
impl Transcript<F97> for Toy {
    fn absorb(&mut self, e: &[F97]) { for x in e { self.0 = self.0.mul(F97(31)).add(*x); } }
    fn squeeze(&mut self) -> F97 { self.0 = self.0.mul(F97(57)).add(F97(5)); self.0 }
}

fn main() -> Result<(), Error> {
    // Prove ∑_{x ∈ {0,1}^2} f(x) · g(x).
    let f = vec![F97(1), F97(2), F97(3), F97(4)];
    let g = vec![F97(5), F97(6), F97(7)]; // shorter than 4: the rest is zero
    let mut claim = F97(1 * 5 + 2 * 6 + 3 * 7);

    // Degree-2 rounds sent as coefficients, c_1 left out.
    let rule = Round::coefficients(2, Some(1))?;
    let mut prover = Vsbw::new(vec![f, g], 2, Order::LowFirst, Product::new(2)?, rule)?;
    let (mut pt, mut vt) = (Toy(F97(0)), Toy(F97(0)));
    for _ in 0..prover.steps() {
        let rule = prover.rule().clone();
        let mut msg = vec![F97::ZERO; rule.message_len()];
        prove_step(&mut prover, &mut pt, &mut msg)?;
        claim = verify_step(&rule, &mut vt, claim, &msg)?.0;
    }
    // The final check is the caller's: here, the claim is f(r) · g(r).
    let fr_gr = prover.finish()?;
    assert_eq!(claim, fr_gr[0].mul(fr_gr[1]));
    Ok(())
}
```

## You have / call

| You have | Call |
|---|---|
| A round polynomial sent as coefficients, entry `o` derived | `Round::coefficients(degree, Some(o))` |
| The same, sent as values at your points (`Point::Infinity` = leading coefficient) | `Round::values(&points, omit)` |
| Gruen's form: round polynomial `eq(w, X) · q(X)`, only `q` sent | `Round::coefficients_eq(degree, omit, w)`, `Round::values_eq(&points, omit, w)` |
| A univariate skip: claim `∑_{x ∈ D} q(x)` | `Round::domain_sum(&domain, degree, None)` |
| Coefficients of `q`, want the message | `rule.encode_coefficients(&coeffs, &mut out)` |
| A message and a numeric claim | `verify_step(&rule, &mut transcript, claim, &msg)` |
| A rule with several outputs | `verify_step_outputs(…, &mut next)` |
| A masked message and pads as symbolic claims | `verify_step_masked(&rule, &mut t, &claim, &msg, &pads)` → next claim, challenge, residual that must be zero |
| A message, want to subtract pads before sending | `mask(&mut msg, &pads)` |
| Tables in memory, `∑_x g(f(x))` | `Vsbw::new(tables, n, order, composition, rule)` |
| Tables in memory, `∑_x eq(w, x) · g(f(x))` | `EqFactored::new(tables, w, order, composition, omit)` |
| Tables too large for memory, read in passes, `∑_x ∏_t f_t(x)` | `Blendy::new(source, order, Product::new(d)?, rule, k, memory)` |
| Tables of small values (integers, GF(2) bits), `∑_x ∏_t f_t(x)` | implement `Small<F>` for the value type, then `SmallValue::new(&[&t1, …], n, order, Product::new(d)?, rule)` |
| A prover, a transcript, a buffer | `prove_step(&mut prover, &mut t, &mut buf)` |
| Tables `a`, `b`, `c`, a point `r`, `∑_x eq(r, x) (a b − c)(x) = claim` (a zero-check) | `ZeroCheck::new(&a, &b, &c, EqPoint::free(r), claim, ZeroCheckConfig { window, memory, parallel })` |
| The same with a univariate skip of the `k` lowest variables | `RsSkip::new(&a, &b, &c, &point, &domain, &extra, parallel)`, then `ZeroCheck::with_skip(&a, &b, &c, point, claim, skip, k, config)` |
| Field values, small values, packed bits as a `Table` | `Values(&t, n)`, `Smalls(&t, n)` (`S: Small<F>`), `Bits(&words, n)` |
| Your own table layout | implement `Table` (`num_vars`, `len`, `read`, `fold_low`; `fold_high` has a default) |
| Bind the `k` low variables of a table by weights | `t.fold_low(&weights, start, &mut out)` (`weights.len() = 2^k`) |
| Bind the high variables, keep `k_low` low ones | `fold_high(&t, k_low, &weights_high, &mut out)` |
| After a skip, one table bound by the skip and by your weights on high variables | `zero_check.capture(table, k_low, &weights_high, &mut out)` |
| `G(1)`, `G(∞)` and the claim of a degree-2 eq-factored round, want the round polynomial | `eq_round(claim, scale, r_j, g1, ginf)` → `[c0, c1, c2, c3]` |
| Your own zero-check driver | `WindowPass::new(max_window, block, parallel)` + `run` (or `run_with::<T, K>`, `run_store_with::<T, K>` to store the bound tables), `window_round`, `memory_round::<F, Portable>` |
| A zero-check over GF(2^128) on AVX-512 | feature `hardware`; `ZeroCheck::<Element, T, NoSkip, Hw>::build(..)` with `ark-hardware`'s `Element` |
| Many zero-checks of one size, without reallocating | `ZeroCheck::build_in(.., buffers)`, then `finish_in()` returns the output and the `ZeroCheckBuffers` for the next |
| The tables a zero-check has stored, bound so far | `zero_check.stored()` → `Some((level, [a, b, c]))` once the first stored pass has run |
| `a · b − c` in memory with eq | `EqFactored::new(vec![a, b, c], w, order, MulSub, omit)` |

Rules: claim, message and next claim.

| Rule | Claim | Next claim |
|---|---|---|
| `coefficients`, `values` | `q(0) + q(1)` | `q(r)` |
| `coefficients_eq`, `values_eq`, `with_eq` | `(1 − w) q(0) + w q(1)` | `eq(w, r) · q(r)` |
| `domain_sum` | `∑_{x ∈ D} q(x)` | `q(r)` |

A rule with nothing left out has a consistency row: `verify_step` checks it
and returns `Error::Rejected` if it fails; `verify_step_masked` returns it as
the residual. A rule with an entry left out derives that entry from the
claim instead.

## Characteristic 2

- Nothing uses the points `2, 3, …` or divides by 2. Points are yours.
- A left-out entry must have a nonzero weight in the claim; constructors
  return `Error::Zero` otherwise. In characteristic 2 that refuses `c_0` in
  a plain Boolean round (`q(0) + q(1)` does not depend on it), and most
  coefficients in a sum over a binary subspace. Use `None` for
  `domain_sum`. In Gruen's form `c_0` has weight 1 and can be left out.
- With nothing left out in a plain Boolean round over characteristic 2, the
  check does not see `c_0`; a wrong `c_0` passes the check and makes the
  next claim wrong, so it is caught later. That is the protocol, not a gap.

## Masked (zero-knowledge) use

The prover computes its message, subtracts pads (`mask`), absorbs and sends
the result. The verifier calls `verify_step_masked` with each pad as an
`Affine::hidden(index)`: it checks nothing and returns the next claim and
residuals as `constant + ∑ coef · pad[index]`. The caller hands those linear
rows to whatever proves statements about the pads (a commitment opening).
See `tests/sumcheck.rs`, `masked_run`.

## Strategies

| Strategy | Sums | Memory | Notes |
|---|---|---|---|
| `Vsbw` | `∑_x g(f(x))` | the tables | linear time; any `Round::coefficients`/`values` rule of the composition's degree |
| `EqFactored` | `∑_x eq(w, x) · g(f(x))` | the tables plus about `2 · 2^(n/2)` for eq | Gruen messages, split eq tables |
| `Blendy` | `∏_t f_t(x)` from a `Source` | `2^s` eq + `3 (d+1)^k + d · 2^k`, then `d · 2^(n − s_switch)` | stages of `k` rounds, one pass each; then in-memory rounds |
| `SmallValue` | `∏_t f_t(x)` over `&[S]` | the borrowed tables plus `d · 2^(n−1)` | round one in small-value arithmetic, then as `Vsbw` |
| `ZeroCheck` | `∑_x eq(r, x) (a b − c)(x)` over `Table`s | `2^p` prefix weights, window buffers, then the stored tables, `⌈len / 2^p⌉` and `2^w` times fewer entries of each | optional skip, windows of `w` rounds (one pass each), over the stored tables once they fit `memory`; low variable first only |

All take `Order::LowFirst` (variable 0, bit 0 of an index, bound first) or
`Order::HighFirst`, and tables shorter than `2^n` (missing entries are zero;
a `Source` yields all `2^n` entries, zeros included). None allocates inside
`message` or `bind`. `Blendy` and `SmallValue` give the same messages,
challenges and final values as `Vsbw` on the same tables and transcript
(`tests/streaming.rs`).

**`Blendy`** (Chiesa, Fenzi, Gruen, Zhang, ePrint 2024/524). The rounds
run in stages of `k`. At the start of a stage after `s` bound variables,
one pass over the source builds, for each assignment of the later
variables, the `2^k` window values of each table with the bound variables
fixed (through an eq table of `2^s` entries), multiplies the `d` window
polynomials in coefficient form and adds the product to an accumulator of
`(d + 1)^k` coefficients; the stage's `k` messages come from that
accumulator. At the first stage boundary where `d · 2^(n − s) ≤ memory`,
one more pass loads the partly bound tables and the rest are `Vsbw`
rounds. Passes: one per stage before the switch, plus one for the switch.
`order` must equal `source.order()` (`Error::Shape` otherwise); for
`Order::HighFirst` the source yields entries in bit-reversed index order
(see the `Source::order` doc). `memory = 0` streams every round;
`memory ≥ d · 2^n` loads everything in one pass. `n = 0` and `k = 0` are
`Error::Shape`; a source error, or a pass shorter than `2^n`, is
`Error::Source`.

**`SmallValue`** (after Bagad, Domb, Thaler and Gruen). The tables are
`&[S]` for a caller type implementing `Small<F>`: a zero, an accumulator
with `acc_one`, `acc_mul` (by a small value), `acc_add`, and lifts into `F`.
Round one multiplies small values only (about `d²/2` per pair) and lifts
`d + 1` sums; binding lifts and folds into field tables, and later rounds
are `Vsbw` rounds. One round only uses small values. The accumulator must
be exact for the sums formed (for example `u64` values below `2^16`,
`d ≤ 4`, a `u128` accumulator); GF(2) bits use AND and XOR.

## Zero-check

```rust
use ark_interop::{FieldElement, RingElement};
use ark_sc::{
    prove_step, verify_step, Bits, EqPoint, Error, StepRule, Strategy, Transcript, ZeroCheck,
    ZeroCheckConfig,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct F97(u32);
impl RingElement for F97 {
    const ZERO: Self = F97(0);
    const ONE: Self = F97(1);
    fn add(self, rhs: Self) -> Self { F97((self.0 + rhs.0) % 97) }
    fn sub(self, rhs: Self) -> Self { F97((self.0 + 97 - rhs.0) % 97) }
    fn mul(self, rhs: Self) -> Self { F97(self.0 * rhs.0 % 97) }
}
impl FieldElement for F97 {
    fn inverse(self) -> Option<Self> { (1..97).map(F97).find(|x| self.mul(*x) == F97::ONE) }
}

/// Not a hash; use a real sponge.
struct Toy(F97);
impl Transcript<F97> for Toy {
    fn absorb(&mut self, e: &[F97]) { for x in e { self.0 = self.0.mul(F97(31)).add(*x); } }
    fn squeeze(&mut self) -> F97 { self.0 = self.0.mul(F97(57)).add(F97(5)); self.0 }
}

fn main() -> Result<(), Error> {
    // c = a AND b on 2^7 bits, so a · b − c vanishes on the cube.
    let a = [0x0123_4567_89ab_cdef_u64, 0xfedc_ba98];
    let b = [0xf0f0_f0f0_0ff0_0ff0_u64, 0x1234_5678];
    let c = [a[0] & b[0], a[1] & b[1]];
    let (ta, tb, tc) = (Bits(&a, 7), Bits(&b, 7), Bits(&c, 7));
    let r = EqPoint::free((10..17).map(F97).collect());
    // Windows of 2 rounds until the three tables fit 3 · 16 field elements.
    let config = ZeroCheckConfig { window: 2, memory: 3 * 16 * 4, parallel: false };
    let mut prover = ZeroCheck::new(&ta, &tb, &tc, r, F97::ZERO, config)?;
    let (mut pt, mut vt) = (Toy(F97(0)), Toy(F97(0)));
    let mut claim = F97::ZERO;
    for _ in 0..prover.steps() {
        let rule = prover.rule().clone();
        let mut msg = vec![F97::ZERO; rule.message_len()];
        prove_step(&mut prover, &mut pt, &mut msg)?;
        claim = verify_step(&rule, &mut vt, claim, &msg)?.0;
    }
    // The final check is the caller's: eq · (a b − c) at the final point.
    let out = prover.finish()?;
    let [va, vb, vc] = out.values;
    assert_eq!(claim, out.eq.mul(va.mul(vb).sub(vc)));
    Ok(())
}
```

**`Table<F>`** (`src/table.rs`). A table of `2^n` entries, index
LSB-first, entries at or past `len()` zero, read in bulk: `read(start,
out)` and `fold_low(weights, start, out)`, which binds the `k` lowest
variables by `2^k` weights (`out[j] = ∑_c weights[c] · entry(j · 2^k + c)`).
Binding to challenges is the eq table of the challenges; a skip binds by its
Lagrange weights. `fold_high(k_low, weights_high, out)` (provided, reads rows
of up to 64 entries) binds the high variables instead. `Table: Sync` so a
pass can split. `Values(&[F], n)` and `Smalls(&[S], n)` (lifted through
`Small::lift`) multiply per entry. `Bits(&[u64], n)` (bit `i % 64` of word
`i / 64`) folds with `2^k ≥ 8` weights by one 256-entry subset-sum table per
byte position of the window: one lookup and one addition per input byte, no
multiplication; `fold_high` does the same per group of 8 rows. Memory: the
borrowed slice and a 256-entry stack table. Implement `Table` for your own
layout (several dense parts, a periodic part) to feed `ZeroCheck`.

**`MulSub`** (`src/mul_sub.rs`). `Composition` with arity 3, degree 2:
`a · b − c` (`a · b + c` in characteristic 2). With `EqFactored` it is an
in-memory zero-check; `ZeroCheck` gives the same messages multiplied by
`eq(r_j, X)` (`tests/zero_check.rs`, `matches_eq_factored_*`).

**`EqPoint<F>`** (`src/eq_point.rs`). The point `r`, each coordinate marked
fixed (public before the transcript starts) or not: `EqPoint::new(coords,
fixed)`, `EqPoint::free(coords)`; `fill(lo, count, out)` writes the eq table
of `count` coordinates. `ZeroCheck` inverts `1 − r_v` for fixed coordinates
in its constructor and for the others in the round; the runs are identical
(`fixed_equals_free_*`).

**`eq_round`** (`src/gruen.rs`). For `h(Y) = scale · eq(r_j, Y) · G(Y)`, `G`
of degree 2: from the claim `h(0) + h(1)`, `G(1)` and `G(∞)` (leading
coefficient) it returns `[c0, c1, c2, c3]` of `h`, with
`G(0) = (claim / scale − r_j G(1)) / (1 − r_j)`. No 2 appears.
`Error::Zero` if `scale` or `1 − r_j` is zero. `ZeroCheck` uses the same
code with the claim kept divided by the scale, so it inverts only `1 − r_j`.

**`WindowPass`, `window_round`, `memory_round`** (`src/window.rs`). The
pieces of `ZeroCheck`, for a caller that drives its own schedule.
`WindowPass::run(a, b, c, prefix, w, e_lo, e_hi, acc)`: with `p` variables
bound by `prefix` (`2^p` weights) and the suffix eq split as
`e_lo ⊗ e_hi`, one read of each table (through `fold_low`) writes the `3^w`
window accumulator `acc[v] = ∑_y eq(r_suffix, y) (ã b̃ − c̃)(v, y)` over
`v ∈ {0, 1, ∞}^w` (base 3, `∞` the leading coefficient). Memory: per slot
(one per thread with `parallel`) `3 · 2^w · block + 4 · 3^w`, allocated in
`new`. `window_round(acc, w, challenges, coords)` gives `(G(1), G(∞))` of
window round `challenges.len()` in `3^w · w` operations, no pass.
`memory_round::<F, K>(a, b, c, e, r_prev)`: on field tables, binds the low
variable to `r_prev` in place (if given) and returns `(G(1), G(∞))` of
`a b − c` with eq weights `e`: one pass, no allocation.

**`SkipKernel`, `RsSkip`, `NoSkip`** (`src/skip.rs`). A first step that
binds the `k` lowest variables at once under its own rule, then supplies the
`2^k` weights `w_s` its challenge gives. Contract: its next claim is
`E(z) · ∑_y eq(r_{k..n}, y) (â b̂ − ĉ)(z, y)` with `f^(z, y) = ∑_s w_s
f(s + 2^k y)` and `E(z) = ∑_s w_s eq(r_{0..k}, s)`. `RsSkip::new(a, b, c,
&point, domain, extra, parallel)`: the univariate skip over `domain` `S`
(`2^k` distinct points), message the coefficients of `q = E · Q`, `E`
interpolating `eq(r_{0..k}, ·)` on `S`, `Q(X) = ∑_y eq(r_{k..n}, y)
(â b̂ − ĉ)(X, y)`; rule `Round::domain_sum(S, 3 (2^k − 1), None)`; weights
`L_s(z)`. `Q` is computed on `S` (one read of each table) and on the first
`2^k − 1` points of `extra` (one `fold_low` pass per point and table), then
interpolated. Over GF(2^128) take `S` a subspace and `extra` a shift of it;
no point `2, 3, …` is used. Memory: per slot `3 · 2^k · B + 3 B +
2 (2^(k+1) − 1)`, `B ≈ 2^((n−k)/2)`, plus `(2^k − 1) · 2^k` Lagrange
weights. `NoSkip` (no values) is the type parameter of a `ZeroCheck` without
a skip.

**`ZeroCheck`** (`src/zero_check.rs`). Proves `∑_x eq(r, x) (a b − c)(x) =
claim`, variable 0 first: the optional skip; windows of `config.window`
(`1 ..= 4`) rounds to the end, one `WindowPass` each, the bound prefix
applied by weights (the skip's, then the eq tables of the challenges). From
the first window boundary where `3 · 2^m · size_of::<F>() ≤ config.memory`
on, each pass also stores the tables bound up to the window's start
(`WindowPass::run_store_with`, every entry that can be nonzero:
`⌈len / 2^p⌉` of each table), and the next pass reads those, binding only
the previous window's variables (by the eq table of its challenges, through
`Kernels::fold_values`) into the other set of buffers: each pass reads
tables `2^w` times shorter than the one before, and every round of a window
after its first is free. `finish` binds the last window's variables of the
last stored set. A `c` with no stored entries is skipped; a window pass
skips the products of the blocks past the stored entries of `a` or of `b`
(they are zero) and shares only the blocks with stored entries among the
threads. Every non-skip round
has the rule `Round::coefficients(3, Some(1))` (message `c0, c2, c3` of
`h`); the strategy tracks its claim itself (from `claim`, then the skip
rule's next claim, then `h(ρ)`). Its rule type `ZeroCheckRule` dispatches
the first step to the skip's rule (`is_skip()`); the skip rule must have
challenge `F` and one output. `finish` returns `ZeroCheckOutput { values:
[a, b, c] at the final point, eq, challenges }`; the final claim is
`eq · (a b − c)`. `schedule()` shows the windows and where the tables are
first stored; `stored()` gives the current stored set (the variables bound
in it and the entries of `a`, `b`, `c`), for a caller that adds a term of
its own to the last rounds. Memory: the borrowed tables, `2^p` prefix weights (`p` the
variables bound when the tables are first stored; `2^n` with `memory = 0`),
the window buffers, and two sets of stored tables, `⌈len / 2^p⌉` and
`2^w` times fewer entries of each; all
allocated in the constructor, so `message` and `bind` do not allocate. The
stored tables' buffers can be handed from one zero-check to the next:
`build_in(.., buffers)` reuses a `ZeroCheckBuffers` from an earlier
`finish_in()` (each buffer long enough is used as it is, unzeroed: every
entry the zero-check reads it writes first)
(rayon's own bookkeeping aside, with `parallel`). Passes over the tables: the
skip's `2^k` (one read, `2^k − 1` folds), then one per window.
`capture(table, k_low, weights_high, out)` (after the skip)
binds one table by the skip's weights and by caller weights on high
variables, leaving `k_low` free; it allocates `out.len()` with a skip.

**`Kernels`, `Portable`, `Hw`** (`src/kernels.rs`, `src/hw.rs`). The inner
loops as a type parameter of `ZeroCheck` (default `Portable`):
`fold_low_bits`, `fold_high_bits`, `eq_round_pass` (bind by `r_prev` in
place, then `(G(1), G(∞))` of `a b`), and, with portable defaults,
`eq_round_into` (bind into separate outputs, inputs unchanged),
`fold_values` (bind the low variables of a field table by weights),
`window_products` (the `3^w` products of a window, summed over suffixes with
eq weights) and `store_values` (copy a block of a table a pass stores; `Hw`
writes it past the caches). `Portable` is generic and safe; a field with faster code
supplies its own set, which must give the same results. `ZeroCheck` calls
`eq_round_pass`, `eq_round_into` and (through `WindowPass::run_with` and
`run_store_with`) `window_products`, `fold_values` and `store_values`; `Bits` uses the portable bit folds, a caller's own
`Table` may use `K`'s. `Hw` (feature `hardware`, optional dependency
`ark-hardware` with `gf2-128`) is the set for `ark-hardware`'s GF(2^128)
`Element` on that crate's AVX-512 kernels (GFNI, VPCLMULQDQ), detected at
compile time or, with `ark-hardware`'s `std`, at run time; on other CPUs
its portable code. Calls outside the shapes those kernels take go to
`Portable`. `tests/hardware.rs` checks every kernel and whole runs against
`Portable`, bit for bit.

**Feature `parallel`** (`rayon`, off by default). Every pass (window, with
or without a store, skip, `eq_round_pass`, `eq_round_into`, and `Hw`'s
kernels) splits its index
range into chunks, accumulates per chunk and merges in chunk order; field
sums are exact, so the results are those of the serial run
(`serial_equals_parallel_*`). `ZeroCheckConfig::parallel` and `RsSkip`'s
`parallel` switch the strategy's passes on or off at run time.

## Errors

| Error | When |
|---|---|
| `Length` | a buffer or message has the wrong length |
| `Rejected` | a message fails the rule's consistency row |
| `Zero` | equal points, or a left-out entry of weight zero |
| `Sequence` | `message` twice, `bind` before `message`, `finish` early |
| `Sample` | a rule's sampler gave up (none of the crate's rules can) |
| `Shape` | unsupported degree, arity or number of variables |
| `Source` | a `Source` failed to read |

Library code does not panic.

## What is proved

The verifier core (`src/core_fns.rs`), `Round` (`src/round.rs`), `Vsbw`
(`src/vsbw.rs`) and `Product` (`src/composition.rs`) are extracted to Lean
and proved against z-lean's step-rule specification
(`IOPKnowledge/StepRule.lean`, `StepSequence.lean`) and against z-lean's
sumcheck protocol (`SumcheckProtocol`). Files, hypotheses and
limits:
[`proofs/sc-verifier/NOTES.md`](https://github.com/arkworks-rs/pq/blob/main/crates/sc/proofs/sc-verifier/NOTES.md).

- Every `Round` a constructor returns is the round its arguments describe,
  and its `agreement_bound` is a correct error count, characteristic 2
  included.
- `verify_step` with a `Round` returns `Rejected` exactly when the
  polynomial the message describes does not match the claim, and otherwise
  that polynomial's next claim at the transcript's challenge
  (`verify_step_round`).
- A run of `verify_step` calls is sound: with a false initial claim and
  uniform challenges, the verifier accepts every step and ends with the
  true final value with probability at most `∑_j agreement_bound_j / |F|`
  (`verifier_soundness`). This is the interactive protocol; Fiat–Shamir is
  out of scope.
- That run is sumcheck in z-lean's sense (`SumcheckProtocol`): when every
  round sums over one domain `D` (Boolean rounds, plain or eq-factored, or
  domain sums over the same `D`), the extracted verifier accepts every step
  and ends with `p(r)` exactly when z-lean's sumcheck verifier accepts the
  same round polynomials (`rust_accepts_iff`). So with a false claim about
  `∑_{x ∈ D^n} p(x)` it accepts with probability at most
  `n · maxIndDegree(p) / |F|` (`rust_sumcheck_soundness`, from z-lean's
  `soundness_dishonest`).
- `Vsbw` with `Product` is complete. For tables `f_1, …, f_a` of size at most
  `2^n`, any Boolean `Round` of degree `a`, either order and any challenges,
  every call of the run (`new`, `message`, `bind`, `finish`) returns `Ok`.
  The extracted verifier accepts every message from the true sum and ends
  with `p(r)`, where `p` is the product of the tables' multilinear
  extensions. Each message is z-lean's honest round polynomial for `p`, and
  the product of what `finish` returns is `p(r)` (`vsbw_complete`). So the
  verifier accepts with probability 1 (`vsbw_perfect_completeness`).

The hypothesis is that your `RingElement`/`FieldElement` impl is a field
(and `clone` is the identity, as for any `Copy` type).

## Limits

- The verifier functions allocate a few small vectors per step; the
  provers do not allocate per round.
- `Product` handles up to 32 tables. Other compositions implement
  `Composition` themselves.
- Proved in Lean: the verifier with `Round` rules only (see "What is
  proved"). The masked verifier, zero knowledge, the provers and
  Fiat–Shamir are not proved.
- `ZeroCheck` binds low variables first only, the composition is
  `a · b − c` only, and the round rule is `Round::coefficients(3, Some(1))`
  only.
- Not done: hardware kernels for GF(2^128) (feature `hardware`, `Hw`);
  until then `Bits` and `ZeroCheck` run the portable code.
- Not done: window provers for `Product`; `Blendy` and `SmallValue` for compositions
  other than `Product`, or with Gruen's eq factor; small-value rounds past
  round one; `Unreduced` is not used by any strategy yet (`SmallValue`
  multiplies small values, not field elements, so it has its own trait
  `Small`).

Tables with 64 weighted bits per entry can expose a contiguous range with `Table::weighted_words`. For a three-round product window with shared weights, `Kernels::weighted_word_products` folds each range directly into the window accumulator. When the low suffix weights `e_lo` are a product of three factors over their low three, middle and high bits (an eq table is), a worker passes its whole run of such blocks to `Kernels::word_window3` with the factors; `WindowPass` reads the factors off `e_lo` and checks them against every entry, and uses the block-by-block path otherwise. A stored pass of width 3 whose prefix binds three variables does the same through `Kernels::word_window3_store`, which also writes the bound entries of `a` and `b`.

Repeated proofs with matching window dimensions and pool size reuse the window scratch in `ZeroCheckBuffers`. Four ranges per worker allow work stealing when table lengths differ.
