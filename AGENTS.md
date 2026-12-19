# Notes for agents working on this repository

Two kinds of agent arrive here.

- **You want to use the library** (you are writing cryptographic software of
  any kind, such as a proof system, a signature scheme or an FHE application,
  and need a Merkle commitment). Read
  [`crates/merkle-commitment/README.md`](crates/merkle-commitment/README.md).
  It has the dependency line, a working example, the table of which call fits
  what you have, and the mistakes to avoid. Nothing below is for you.
- **You are changing this repository.** Read the rest of this file.

## READMEs

Every README in this repository is written for coding agents. The text for
humans is `crates/merkle-commitment/HUMANS.md`, for `ark-codes`
`crates/codes/HUMANS.md`, and for `ark-transforms`
`crates/transforms/HUMANS.md`.

### Which README "the README" is

**"Update the README", with no path, means the README of the crate or
directory your change is in.** For work on `ark-mc` that is
`crates/merkle-commitment/README.md`. It is not the root `README.md`.

- Edit the root `README.md` only when the user names it, or when what it
  holds has changed: the list of crates, a headline number, a link.
- If a request could mean more than one file, edit the nearest one and say
  which file you edited in the first line of your reply.
- When you finish, name every README you changed. Do not change one silently
  because it was near the code.

### What each file is for

| File | Purpose | Holds | Does not hold |
|---|---|---|---|
| `README.md` (root) | Index of the repository. | What each crate is, a link to its README, a few headline numbers. | How to call anything. |
| `crates/merkle-commitment/README.md` | The front door of `ark-mc`. It is also the crate's rustdoc front page (`#![doc = include_str!]` in `lib.rs`) and what crates.io shows. | Whether to depend on it, the dependency line, a compiling example, "you have X, call Y", mistakes to avoid, the bench command, benchmark tables, the scope of the proofs, guarantees and limits. | How to work on the repository. |
| `crates/merkle-commitment/HUMANS.md`, `crates/codes/HUMANS.md`, `crates/transforms/HUMANS.md` | The maintainer's own text for people. | Motivation and background. | **Never edit it** unless the user asks for that file by name. Link to it freely. |
| `crates/hashers/README.md`, `crates/hardware/README.md`, `crates/interop/README.md` | The front door of each supporting crate. | What the crate provides, what is tested and proved. | `ark-mc` usage. |
| `benches/README.md` | How to run and read the comparison benchmarks. | One command per benchmark, its variables, how to report numbers. | Results (those are in the `ark-mc` README). |
| `crates/merkle-commitment/benches/README.md` | The crate's own criterion benchmarks. | Baseline and comparison commands. | |
| `crates/merkle-commitment/docs/tex/README.md` | How to build the PDFs. | Build commands. | |
| `crates/merkle-commitment/CHANGELOG.md` | What changed. | Every public addition, change and breaking change. | |
| `AGENTS.md` (this file) | Rules for agents changing the repository. | | Library usage. |

### Rules for editing a README

- **Keep the note at the top**: that the file is written for agents, with the
  link to `HUMANS.md`. A new README gets the same note.
- **One home per fact.** A call, a number or a limit is written in one file,
  and the others link to it. Do not copy a table into a second README.
- **Write for an agent deciding in a few minutes.** Lead with what the thing
  is and when not to use it. Then the shortest working call. Give exact
  names, types, commands and error values. No marketing and no history.
- **Examples compile.** Every `rust` block in
  `crates/merkle-commitment/README.md` is compiled and run by
  `cargo test -p ark-mc --doc --features blake3`. Run it after editing that
  file. No placeholders such as `/* ... */`.
- **Links in `crates/merkle-commitment/README.md` are absolute**
  (`https://github.com/arkworks-rs/pq/blob/main/...`), because the file is
  also read on docs.rs and crates.io, where relative links break. Links in
  the other READMEs are relative.
- **A number carries its machine, thread count and command**, and changes
  only after it has been measured again.
- **A claim about a proof or a test names the file** that holds it, and is
  checked against that file before it is written.
- **When the public API changes**, update in the same pull request: the
  "you have X, call Y" table and the mistakes list in the `ark-mc` README if
  they are affected, `CHANGELOG.md`, and `docs/PANIC_INVENTORY.md` if a new
  path can be reached by a verifier.

## Building, testing, proofs

- `cargo fmt --all --check`, `cargo clippy --all-targets -p ark-mc --features sha256,blake3,hardware,parallel -- -D warnings`, `cargo test --workspace --features sha256,blake3,hardware,parallel`.
- Library code must not panic on any input; `unwrap`, `expect` and `panic!`
  are lint warnings outside tests. Preconditions that remain are listed in
  [`docs/PANIC_INVENTORY.md`](crates/merkle-commitment/docs/PANIC_INVENTORY.md).
- `unsafe` goes in `ark-hardware` only, each routine tested against the
  portable code.
- The SHA-256 direct tree is extracted to Lean (`cargo hax`). CI re-extracts
  and compares with the committed files, so a change to extracted code
  (`tree/`, `core/`, `hashers/staging.rs`, the SHA-256 hashers) needs the
  extraction and possibly the proofs updated. `blake3_byte_layout.rs` is not
  extracted.
- `RingElement` and `FieldElement` live in `ark-interop`. A crate that needs
  them depends on `ark-interop` directly; no crate re-exports them. They are
  extracted on their own (`cargo hax extract -p ark-interop interop`), and the
  Lean projects that use them require `crates/interop/proofs/interop/lean` by
  path.
- `crates/transforms/src/subspace.rs` is extracted the same way
  (`cargo hax extract -p ark-transforms subspace`); its proofs and their
  limits are in `crates/transforms/proofs/subspace/NOTES.md`.
- `crates/transforms/src/two_adic.rs` likewise
  (`cargo hax extract -p ark-transforms two-adic`), in its own Lean project:
  `crates/transforms/proofs/two-adic/NOTES.md`. Extracted files use index
  `while` loops; an iterator adaptor or a `core` method Aeneas has no model
  of (`reverse_bits`, for one) breaks the extraction.
- `crates/codes/src/reed_solomon.rs` is extracted the same way
  (`cargo hax extract -p ark-codes reed-solomon`, feature `reed-solomon`).
  Its Lean project requires the ark-transforms one by path, so a change to
  `subspace.rs` can break the ark-codes proofs too. Proofs and limits:
  `crates/codes/proofs/reed-solomon/NOTES.md`.
- `crates/sc` (`ark-sc`, sumcheck): its verifier core (`src/core_fns.rs`),
  `Round` (`src/round.rs`), the prover `Vsbw` (`src/vsbw.rs`) and `Product`
  (`src/composition.rs`) are extracted
  (`cargo hax extract -p ark-sc sc-verifier`) and proved against z-lean's
  `IOPKnowledge/StepRule.lean` and `StepSequence.lean` and its sumcheck
  protocol (`SumcheckProtocol`); proofs and limits
  are in `crates/sc/proofs/sc-verifier/NOTES.md`. Keep those files as index
  `while` loops with no early return inside a loop, and without `min`,
  `max` or `checked_shl` (Aeneas has no model of them). Its README, with a
  compiling example, is `crates/sc/README.md`; its changes go in
  `crates/sc/CHANGELOG.md`. Every rule must work in characteristic 2: no
  points `2, 3, …`, no division by 2; tests run over GF(2^128) as well as a
  prime field. The zero-check's SIMD kernels live in `ark-hardware`
  (`ark_transforms::gf2_128_zero_check`); ark-sc stays `no_std` without
  `unsafe` and reaches them only through `Hw` (feature `hardware`), which must
  equal `Portable` bit for bit (`crates/sc/tests/hardware.rs`).
- Digests are frozen by `tests/vectors.rs`. A change that moves them is a
  breaking change.
- Benchmarks live in `benches/`, a separate workspace. `your_shape` is the
  CI speed gate; `zook_shape` is a large commitment hashed in blocks (2^18
  rows of 512 bytes), the shape one proof system produces.
- The library is a general Merkle commitment. Do not write a README, a doc
  comment or an error message as if every caller were a proof system: say
  "committer" and "verifier", and name proof systems only as one use among
  others (signature schemes, FHE, MPC, any post-quantum design).
