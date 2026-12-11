# Notes on the proof run that re-targets the specifications

Decisions and blocked steps, as the run went. The pull request summarises
them.

## Timeline

- Start 06:46 CET, 2026-12-11. Budget: 8 hours.
- A network outage (the API could not be reached) stopped all work from
  roughly 08:00 to 13:30. The time lost is not counted against the budget,
  so the deadline moves later by the same amount.

## Toolchain

- `sha256-direct` moved from Lean 4.31 / hax-lean v0.3.17 / Aeneas
  `nightly-2026.09.03-6852e64` to Lean 4.35 / hax-lean v0.3.42 / Aeneas
  `pereq-dev/aeneas@2b9e3ea4662b48c19262be759dbb704f20c24364` (the revision
  hax-lean v0.3.42 pins) / Mathlib v4.35.0. It also gained two dependencies:
  - z-lean (package `sumcheck`) at `9a3b678842b359ad00c875cb9472db87aa11a143`;
  - fips-180-4-lean (package `«fips-pub-180-4»`) at
    `f30e5e23f296e4fe41fa63a0d75cf0c447ec1b36`.
- The extraction (`Extraction/`) was not regenerated. It builds unchanged
  with the new libraries.
- The proofs needed repair for these library changes:
  - `do` blocks now elaborate to `RustM.bind`, so `bind_tc_ok` no longer fires
    and `bind_ok` is needed;
  - `Array`, `Slice` and `Vec` are no longer subtypes of `List`; they are
    structures over `ListN`, built with `Array.from`/`Slice.from`/`Vec.from`;
  - `to_le_bytes` is now `array_from_fn`;
  - index specs return their outputs in a new order.

  Where a definition or statement built an array with `⟨l, h⟩`, it now uses
  `….from l h`, which means the same thing. Each such change is listed in the
  pull request.
- CI does not build the Lean proofs: it runs the Rust jobs and the sorry
  budget. The Lean build is checked locally with `lake build`.
- `sha256-portable` (crates/hashers) is imported by this project, so it is
  now also compiled with Lean 4.35 here. Its own `lean-toolchain` and
  `hax.toml` are unchanged.

## Moves

Pure definitions moved, unchanged, into files that import no proof:
- `CommitSpec.lean`: the pure commit, from `Commit.lean`;
- `OvSpec.lean`: the pure open/verify, from `OpenVerifySpec.lean`, which now
  only re-exports it;
- `FipsSpec.lean`: the hand-typed FIPS 180-4, from `Fips180.lean`.

The z-lean and FIPS proofs depend only on these files.
