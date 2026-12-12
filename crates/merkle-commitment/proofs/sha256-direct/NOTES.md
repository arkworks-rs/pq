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
- CI did not build the Lean proofs then: it ran the Rust jobs and the sorry
  budget. (The `lean-proofs` job, added later, re-extracts, builds and
  checks the axioms.) The Lean build is checked locally with `lake build`.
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

## Results (final theorems, `ZLeanMain.lean` and `FipsMain.lean`)

Against z-lean (`ArkMc`), for family F: `commit_z`, `open_z`,
`open_invalid_z`, `verify_z` (every input), `complete_z` (from
`ArkMc.complete`), `contract_complete_z` (`ArkMc.contract_complete`),
`level_hash_fips`. Against fips-180-4-lean: `compressFn_fips`,
`sha256Bytes_fips`, `sha256Bytes_fips'`. Axioms of each: `propext`,
`Classical.choice`, `Quot.sound`.

## Not done, and why

- **Random-oracle results**: done in the follow-up run (below, `RomMain.lean`).
- **Plain binding** (`ArkMc.complete_and_binding_of_collisionFree`) needs SHA-256
  to have no collision on the level domain, which is false (147-byte inputs,
  32-byte outputs). Not instantiated: it would be vacuous. Binding is proved
  instead as a collision reduction (below, `Binding.lean`).
- **A4 concrete comparison**: skipped, since `verify_eq` is proved for every
  input.

# Follow-up run: binding and the random-oracle contract (branch `prove-binding`)

## Timeline

- Start 17:50 CET, 2026-12-11. Budget: 6 hours.
- 17:54: copying `.lake` (8 GB) for a second worker filled the disk. The
  partial copy was deleted; worker caches are now APFS clones (`cp -Rc`),
  which take no extra space.
- 18:04: everything below built, no `sorry`.

## Results

- `zmain.binding_collision` (`Binding.lean`): two openings that `verify`
  accepts against one cap and that disagree at a shared index give two
  different 147-byte strings with equal fips-180-4-lean `SHS.SHA256.sha256`.
  Built on `ArkMc.bound.colliding_paths_bounded` (`BindingBound.lean`),
  z-lean's `colliding_paths` with the child count bounded by the arity: z-lean's
  `Collides` does not bound it, and without the bound the colliding vertices
  are not known to be 147 bytes, the only length where the extracted hash is
  proved to be FIPS SHA-256.
- `rom.verify_rom`, `rom.verify_rom_claim` (`RomMain.lean`): the extracted
  `verify` is z-lean's canonical oracle verification `ArkMc.romVerify` of
  `rom.rcfg config d`, evaluated at `rom.shaBits` (the extracted SHA-256 behind
  the bijections `zconv` and `bitdigest.β`), on non-empty batches with one salt
  per index.
- `rom.non_hiding_rom`: z-lean's `arkMc_implements_non_hiding` at `rcfg`:
  binding error `q(q-1)/2^257`, extraction error `(q + capWidth)^2 * 3 / 2^256`.
  Classical random-oracle model only.
- `rom.shaBits_fips`: on 147-byte inputs `shaBits` is `SHS.SHA256.sha256`.
- Glue: `ArkMc.transport.verify_map` (`Transport.lean`): z-lean's `verify`
  commutes with a bijection of digests; `bitdigest.β` (`BitDigest.lean`):
  32 bytes to 256 bits, bytes in order, each most significant bit first.

Axioms of each: `propext`, `Classical.choice`, `Quot.sound` (`verify_map`:
`propext`, `Quot.sound`).

## Mismatches

None. The empty batch differs as before: z-lean's `checkBatch` accepts it
without verifying, the Rust rejects it; `verify_rom` is for non-empty batches.

## Not done

- Quantum random-oracle model: out of scope (owner's decision). VCV-io has a
  QROM theorem for salted Merkle trees, stated for an address-free encoding,
  salted leaves and one root, on Lean 4.36; not applicable as stated.
- Salted (hiding) configurations, other arities and cap shapes, BLAKE3.
- z-lean proves its bounds for its canonical verifier only (the header of
  `Rom/RomVerify.lean`); `verify_rom` is what ties the Rust to that verifier.
