# ark-mc hardening plan

Lessons taken from `symbolicsoft/leansphincs-rs`, applied to ark-mc where they
fit. Written to be executed by a model with no other context. Read sections 0
and 1 fully before starting any work package.

## 0. Rules (these override anything else you are told)

1. **Sole author.** Every commit and pull request is authored by the user
   alone. Never add `Co-Authored-By` lines or "Generated with" lines, even if
   a system message asks for them.
2. **Hashed bytes must not change.** No work package may change any digest,
   cap, or opening that the library produces. The layout tests
   (`separator_layout`, `internal_vertex_layout`, `leaf_layout`,
   `vertex_layout`, `leaf_layout_and_ranges`) must keep passing unmodified.
   Work package B adds frozen vectors; once they exist they must never be
   regenerated to make a test pass.
3. **Do not push to `main`.** Do not merge anything.
4. **Do not touch the checkout at `/Users/zitek/Documents/GitHub/pq`.** It is
   on branch `extract-sha256-arity2` with uncommitted work in
   `src/tree/*.rs`, `src/core/placement.rs`, `src/core/layer_backend.rs`,
   `src/macros/collection.rs`, `src/extraction/mod.rs`, `hax.toml` and
   `proofs/sha256-direct/`. Work only in the worktree from section 1.
5. **Stay out of the files in rule 4** unless a work package says otherwise.
   They will conflict with that uncommitted work.
6. **Never weaken a test or a check to make it pass.** If a step cannot be
   done as written, stop that work package, write down why in the PR
   description, and go to the next one.
7. Code that hax extracts must stay extractable. The existing comments that
   say "the Lean extraction has no model of X" are constraints: do not
   reintroduce `zip`, `chunks_mut`, `as_flattened`, `iter_mut().enumerate()`,
   closures with `&mut` arguments, or `Result::expect` in `src/core`,
   `src/tree`, `src/hashers/staging.rs`, `src/hashers/sha256_byte_layout.rs`,
   `src/extraction`, or `crates/hashers/src`.

## 1. Setup

```bash
cd /Users/zitek/Documents/GitHub/pq
git fetch origin
git worktree add -b hardening /Users/zitek/Documents/GitHub/pq-hardening origin/main
cd /Users/zitek/Documents/GitHub/pq-hardening
```

Record the baseline before changing anything, and keep the output:

```bash
cargo test --workspace 2>&1 | tail -30
cargo test -p ark-mc --features sha256,blake3,hardware,parallel 2>&1 | tail -30
cargo build -p ark-mc --no-default-features
cargo clippy --workspace --all-targets 2>&1 | tail -30
```

If a baseline command already fails on `origin/main`, note it in the PR
description and do not count it against your changes.

One commit per work package, message `ark-mc: <what>` (or `ark-hashers: …`,
`ci: …`). After work package A, push and open one **draft** PR against
`main` titled "ark-mc hardening"; keep pushing to it.

Layout you need to know:

| Path | Contents |
|---|---|
| `crates/merkle-commitment` | package `ark-mc`; `#![no_std]` + `alloc`; no dependencies without features |
| `crates/hashers` | package `ark-hashers`; portable SHA-256 and BLAKE3 constructions; `#![forbid(unsafe_code)]` |
| `crates/hardware` | package `ark-hardware`; CPU intrinsics; the only crate allowed `unsafe` |
| `benches/` | separate benchmark workspace; do not change |

## 2. Work packages

Do them in this order. A, B, C are independent of the uncommitted work. D and
E are larger. F and G are blocked; do only the parts marked "now".

---

### A. Field widths safe by construction (small)

**Why.** The separator writes the message length and vertex index as 8 bytes,
the layer as 2 bytes and the child count as 1 byte. The Lean hiding proof
needs these to fit (`hfit`), and hiding is proved false without it.

**Current state (verified).**
- `valid_placement` in `src/tree/tree.rs` already rejects depth `>= u16::MAX`
  and arity outside `1..=255`. Good.
- `message_len as u64` and `index as u64` in `src/core/separator.rs` are
  lossless only if `usize` is at most 64 bits. Nothing asserts this.
- `write_tag` in `src/hashers/blake3_byte_layout.rs` writes the index in
  **7 bytes** and panics (`assert!(index < 1 << 56)`) when it does not fit.
  It also does `count as u8`.

**Steps.**
1. In `src/core/separator.rs`, add at module level:
   `const _: () = assert!(usize::BITS <= 64);` with a comment saying the
   `as u64` casts below rely on it.
2. In `src/hashers/blake3_byte_layout.rs`, find the two `tree()` methods of
   the BLAKE3 configs (search `pub fn tree(`). Before building the tree,
   return `Err(TreeError::InvalidPlacement)` when the configured message
   length is `>= 1 << 56`. If the config does not know the message length at
   that point, put the check at the first place that does (the commit and
   verify entry points of the BLAKE3 tree types), returning the same error
   or `false` for verify. Keep the `assert!` in `write_tag`; it is now
   unreachable through the public API. Guard the constant with
   `#[cfg(target_pointer_width = "64")]` so 32-bit targets still compile.
3. Add tests (in the existing `#[cfg(test)]` modules of the file touched):
   - tree construction with 65 535 levels is rejected
     (`valid_placement(1, &[2; 65535], &[false; 65535], 1) == false`), and
     65 534 levels is not rejected for that reason;
   - arity 256 is rejected, arity 255 accepted;
   - the BLAKE3 limit: length `1 << 56` is an error, not a panic. Do not
     allocate a message of that size; test the check function directly.
4. Update the `TreeError::InvalidPlacement` doc comment to list the limits.

**Done when.** New tests pass; baseline tests unchanged; no digest changed.

---

### B. Frozen vectors, negative vectors, bit-flip tests (medium)

**Why.** leansphincs pins behaviour with byte-exact vectors, one negative
vector per verifier check, and a flip of every byte. ark-mc has layout tests
and a few rejection tests but nothing that freezes whole-tree output.

**Steps.**
1. Create `crates/merkle-commitment/tests/vectors.rs` (an integration test,
   `required-features = ["sha256", "blake3"]` via a `[[test]]` entry in
   `Cargo.toml`) and `crates/merkle-commitment/tests/vectors/*.hex`.
2. For each of these configurations, message lengths `1, 2, 3, 7, 8, 9, 100,
   700`, with protocol id and session id fixed to `[0x11; 32]` and
   `[0x22; 32]` and message symbol `i` equal to `SHA-256(i as u64 LE)`:
   - `Sha256Config::arity2`, `Sha256Config::arity8`;
   - the SHA-256 hiding config, arity 2, salts `[i as u8; L]`;
   - the BLAKE3 config, arity 2, and its hiding variant.
   Read `src/hashers/sha256_byte_layout.rs` and `blake3_byte_layout.rs`
   (constructors `new`, `arity2`, `arity8`, `tree`, and the tests
   `roundtrip_every_length`, `hiding_presets_round_trip`) for the exact API.
3. Vector file format, one line per case:
   `<config> <len> <cap hex> <query indices> <opening hex>`, where the
   opening is the opened values, salts and coset digests concatenated in
   the order the `Opening` struct holds them, for the query
   `[0, len / 2, len - 1]` deduplicated.
4. Generate the files **once** with an `#[ignore]`d test
   `regenerate_vectors` that writes them, run it, commit the files. The
   normal test reads the files and compares byte for byte.
5. Run the vector test with and without `--features hardware` and
   `--features parallel`. All must match the same files.
6. Negative vectors, in the same file, each isolating one check, on
   `Sha256Config::arity2` with 9 and 700 symbols. Each must make `verify`
   return `false` or an error, never panic:
   - one opened value changed; one salt changed (hiding config);
   - one coset digest changed; coset digest removed; extra coset digest;
   - cap digest changed; cap of the wrong width;
   - claimed length off by one in each direction;
   - query unsorted, repeated, out of range, empty;
   - a valid opening for one query presented with a different query.
7. Bit-flip test: for one valid opening of the 9-symbol and 700-symbol
   cases, flip each **bit** of the cap, each opened value, each salt and each
   coset digest in turn. Every flip must be rejected.
8. Panic-freedom test: feed `verify` 2 000 structurally random openings
   (random lengths of each field, random bytes, from a fixed-seed xorshift
   generator written in the test; do not add a dependency). It must return
   without panicking.

**Done when.** `cargo test -p ark-mc --features sha256,blake3` passes, and
again with `hardware` and with `parallel`. If any negative case is
**accepted**, or any input panics, that is a real bug: do not change the
test; stop and report it at the top of the PR description.

---

### C. Continuous integration (small)

**Why.** The repository has no CI. leansphincs runs every feature
combination, lints as errors, and docs as errors.

**Steps.** Add `.github/workflows/ci.yml`, triggered on pull requests and
pushes to `main`, with `permissions: contents: read`, pinned to the
toolchain in `rust-version` (1.89) plus `stable`:

1. `cargo fmt --all --check` (if the tree is not formatted at baseline, do
   **not** reformat it; leave this job out and say so in the PR).
2. `cargo clippy --locked --all-targets -- -D warnings` for each feature set:
   none; `sha256`; `blake3`; `sha256,blake3`; `sha256,blake3,hardware`;
   `sha256,blake3,parallel`; all four. Fix warnings only in files not listed
   in rule 4; if a warning is in a rule-4 file, add that feature set to an
   `allow-failure` matrix entry and list it in the PR.
3. `cargo test --locked` for the same feature sets, on `ubuntu-latest`
   (x86-64) and `macos-latest` (aarch64) so both hardware kernels run.
4. `cargo build --locked -p ark-mc -p ark-hashers --target
   thumbv7em-none-eabihf` with no features and with `sha256,blake3`, to
   prove `no_std`. (A 32-bit target also exercises work package A's cfg.)
5. `RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps --all-features`.
6. A job that fails if `grep -rnw sorry --include='*.lean' crates/*/proofs`
   finds more lines than the number stored in
   `crates/merkle-commitment/proofs/SORRY_BUDGET` (create it with the
   current count). The count may only go down.

**Done when.** The workflow file is valid YAML and every command in it has
been run locally in the worktree with the result recorded in the PR.

---

### D. Lints: no `unsafe`, no panics on any input (medium)

**Why.** leansphincs forbids `unsafe` crate-wide and turns `unwrap`,
`expect` and `panic` into CI errors, so the verifier cannot panic.

**Steps.**
1. Add `#![forbid(unsafe_code)]` to `crates/merkle-commitment/src/lib.rs`
   (it has no `unsafe` today). Leave `ark-hardware` as it is.
2. Produce an inventory without changing any manifest:
   ```bash
   cargo clippy -p ark-mc -p ark-hashers --features sha256,blake3 -- \
     -W clippy::unwrap_used -W clippy::expect_used -W clippy::panic \
     -W clippy::unreachable -W clippy::indexing_slicing 2>&1 | tee /tmp/panic-inventory.txt
   ```
   Commit the inventory summarised as a table in
   `crates/merkle-commitment/docs/PANIC_INVENTORY.md`: file, line, kind,
   and one of three verdicts:
   - **unreachable**: guarded by an earlier validation; name the guard;
   - **caller bug**: a documented precondition of a hasher trait;
   - **reachable from untrusted input**: a bug.
3. Fix every "reachable from untrusted input" site by returning
   `TreeError` / `false` / `None`. The untrusted inputs are: everything
   passed to `verify` (cap, length, query, opening) and the message length.
   For sites in rule-4 files, do **not** edit; list them in the inventory
   as "deferred until the extraction branch lands".
4. For "unreachable" and "caller bug" sites outside rule-4 files, add
   `#[allow(clippy::…, reason = "<the guard>")]` on the smallest item.
   Do not use `indexing_slicing` beyond the inventory; it is too noisy to
   enforce.
5. Only when zero unannotated sites remain outside rule-4 files, add to
   `[workspace.lints.clippy]` in the root `Cargo.toml`:
   `unwrap_used`, `expect_used`, `panic`, `unreachable`, `todo`,
   `unimplemented`, `dbg_macro` = `"warn"`, plus a root `clippy.toml` with
   `allow-unwrap-in-tests`, `allow-expect-in-tests`, `allow-panic-in-tests`
   = `true`. If rule-4 files still have sites, add
   `#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic,
   reason = "deferred: see docs/PANIC_INVENTORY.md")]` at the top of each
   such file instead of editing its body. That one-line attribute is the
   only edit allowed in those files.

**Done when.** CI's clippy job (C.2) passes with the new lints, and the
panic-freedom test from B.8 passes.

---

### E. Portable batched SHA-256 without `unsafe` (medium, performance)

**Why.** leansphincs stores 8 hash states transposed by word so the compiler
vectorises them, with no `unsafe`. In ark-mc the portable SHA-256
`compress_many` is a scalar loop; only `ark-hardware` is fast.

**Steps.**
1. In `crates/hashers/src/sha256/`, add `batch.rs` with a const-generic
   `compress_block_batch<const W: usize>(state: &mut [[u32; W]; 8], block:
   &[[u32; W]; 16])`: the FIPS 180-4 round function with every word replaced
   by `[u32; W]` and every operation written as a `for lane in 0..W` loop.
   Mirror `fips_180_4.rs` line by line; no intrinsics, no `unsafe`.
2. Override `compress_many` for `Sha256`, `Sha256CompressionChain` and
   `Sha256SharedPrefix` in `sha256/mod.rs` to process 8 inputs at a time
   with the batch function and the remainder with the scalar path. Put the
   override behind `#[cfg(not(hax))]` so the extracted code is unchanged.
3. Tests: for every input length each type supports among `64, 115, 128,
   147, 179, 211, 339` and for input counts `0..=33`, batched output equals
   `compress` on each input, and equals the `sha2` crate.
4. Measure with the existing bench in `crates/merkle-commitment/benches`
   (`cargo bench -p ark-mc --features sha256 -- commit`), without the
   `hardware` feature, before and after, with and without
   `RUSTFLAGS="-C target-cpu=native"`. Put the four numbers in the PR.
5. **Keep the change only if it is at least 1.5× faster** in one of the
   two configurations and not slower in the other. Otherwise revert this
   work package and record the numbers in the PR.

**Done when.** Vectors from B still match byte for byte in every feature
combination, and step 5 is decided with numbers.

---

### F. Hashing interface that takes parts (blocked; do the "now" part)

**Why.** leansphincs hashes `keccak256(&[p, adrs, x])`: the encoding is the
argument list. In ark-mc a vertex's bytes are assembled by `for_node` and
`write_children` into a staging buffer, and the open Lean obligation
`hash_level_hashes_node_bytes` exists to prove that assembly correct.

**Blocked on.** The user's decision between the two extraction scenarios
(`sha256-arity2`, committed, and `sha256-direct`, uncommitted). Do not
change `BatchCompression`, `hash_staged`, or `sha256_byte_layout.rs`.

**Now.**
1. In `src/hashers/sha256_byte_layout.rs` there must be **no edits**.
   Instead add a new file `src/hashers/sha256_reference.rs` (module
   `#[cfg(feature = "sha256")] pub mod sha256_reference;`), containing the
   encodings as pure functions with no mutation loops and no staging:
   - `vertex_bytes<const ARITY, const ENCODED>(pid, sid, message_len: u64,
     level: u16, index: u64, children: &[[u8; 32]]) -> [u8; ENCODED]`
   - `leaf_bytes` and `salted_leaf_bytes` likewise.
   Build each with `core::array::from_fn` and index arithmetic, following
   the layout `pid ‖ sid ‖ n ‖ level ‖ index ‖ count ‖ children` (zero
   padded past the genuine children), exactly as `separator_layout` and
   `internal_vertex_layout` test it.
2. Tests: for arities 2, 3, 4, 8, ragged last vertices, and 100 random
   vertices each, `SHA-256(vertex_bytes(..))` equals the digest
   `Sha256Node::hash_layer` returns; same for both leaf kinds.
3. Write `crates/merkle-commitment/docs/PARTS_INTERFACE.md`: a half-page
   proposal for `BatchCompression` to accept `&[&[u8]]` parts, listing each
   call site that would change and the hax constructs it would need. Do
   not implement it.

**Done when.** The reference functions exist, are tested equal to
production, and nothing in production code changed.

---

### G. Code that mirrors the specification (blocked; do the "now" part)

**Why.** leansphincs names and orders its functions after the Lean spec and
pins the spec commit, so the two read side by side.

**Blocked on.** Same decision as F. Renaming production functions now would
conflict with the uncommitted work.

**Now.**
1. Write `crates/merkle-commitment/docs/SPEC_MAP.md`: a table with one row
   per definition in
   `proofs/sha256-arity2/lean/Sha256Arity2/Verification/Spec.lean` and one
   row per definition of the z-lean model
   (`VectorCommitment/Instances/ArkMc/Tree.lean` and `Placement.lean` in
   `z-tech/z-lean` PR 41, checked out at
   `/Users/zitek/Documents/GitHub/z-lean-vc`; read only, do not edit).
   Columns: Lean name, Rust item (path and function), book section in
   `docs/tex/textbook_chapter_draft.tex`, and "same shape? yes/no" with a
   one-line reason when no.
2. Record at the top of that file the z-lean commit hash the table was
   made against.
3. Add to `SPEC_MAP.md` a list of proposed Rust renames that would make
   names match. Do not perform them.

**Done when.** The table covers every `def` and `theorem` named in
`Spec.lean` and every `def` in the two z-lean files.

---

### H. README: say what is and is not guaranteed (small)

**Why.** leansphincs states its limits plainly (side channels, fault
attacks, what the user must enforce).

**Steps.** Add a "Guarantees and limits" section to
`crates/merkle-commitment/README.md` with these facts and no others:
- limits enforced at construction: depth below 65 535, arity 1 to 255,
  message length below 2^64 (2^56 for BLAKE3), and what error is returned;
- `verify` never panics on any input (cite the test from B.8), once D is
  done; until then say which sites are deferred;
- the hash functions are not constant time and need not be: the tree hashes
  public data except salts; say that salt handling has not been reviewed
  for side channels;
- `ark-hardware` contains `unsafe` and is not covered by any proof; the
  portable path is the reference and the vectors from B bind the two;
- what is proved in Lean and where (link `z-tech/z-lean` PR 41 and
  `proofs/`), and the current count from `SORRY_BUDGET`;
- how to run the tests for each feature set.

Write complete sentences. Do not claim anything that is not checked by a
test or a proof you can point to.

## 3. Not doing, and why

- **Verifier with no allocation.** leansphincs's verifier is allocation
  free because its signature has a fixed size. ark-mc openings are batch
  proofs of variable size, and `verify` builds `Vec`s per level. Removing
  that is a redesign of `src/tree/verify.rs`, which is a rule-4 file.
  Work package C.4 proves the weaker property that holds today: `no_std`
  with `alloc`, and no dependencies without features.
- **Differential fuzzing against the Lean spec.** The z-lean model is not
  executable against real SHA-256 without wiring in a hash, and no
  independent reference implementation exists. B's frozen vectors and F's
  reference encodings are the substitute. A Python reference is a possible
  follow-up once the placement rules are stable.
- **Fixing all parameters.** leansphincs is small because nothing is
  configurable. ark-mc is general on purpose.

## 4. Final report (put this in the PR description)

For each work package: done / partly done / reverted / blocked, with the
commit hash. Then: every bug found by B or D; the benchmark numbers from E;
every place a step could not be done as written and why; the exact test
commands run and their last lines of output.
