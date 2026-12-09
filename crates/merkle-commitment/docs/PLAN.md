# Merkle commitment — plan

Dependency-ordered waves; everything within a wave is independent. Owner:
**AZ** = design/proof statements only Andrew makes; **CC** = mechanical, delegable.
Status: `[x]` done · `[~]` partial · `[ ]` open.

Critical path: D1 → T6/T7 → T8 → L3. The code side is off the critical path.

## Wave 0 — decisions (locked 2026-08-25)
- [x] D1 byte-level facts: λ generic; widths/encoding are instantiation parameters; pid zero-padded to 2λ; 0-based indices; designated pad symbol; leaf bytes ν‖τ‖y.
- [x] D2 padding lives inside h^int (D^{≤a}, "pad-and-hash").
- [x] D3 names: `ark-hashers` owns raw SHA-256 compression and fixed-input constructions; `ark-mc` owns `LayerHasher` and tree structure only. The removed `PadAndHash` / `SaltAndHash` byte-hash defaults are superseded by fixed-input constructions.

## Wave 1 — alignment (done 2026-08-25)
- [x] T1 tex errors (remark arity order, padding location, pid padding).
- [x] T3 tex polish (N_j, y^{(j)}, In/Out/I/[n] defined, `\floorplan`, unused macros, headings, `\url`).
- [x] T4 shape recurrence + Validity paragraph.
- [x] T5 "commitment is (rt, n)" in Commit.
- [x] K1 fixed-input SHA-256 constructions for 64, 128, 256, and 512-byte encodings; K2/K3 leaf order + index origin aligned; K8 spec tests per count.
- [x] K9 ark-interop versioning discipline: workspace dep, lockstep versions, no re-exports, leaf crate; `scripts/check-workspace.sh` + `invariants`/`semver` CI jobs.
- [~] L1 hax extraction of `ark-hashers` (sorry-free). Re-extract only raw SHA-256 block compression and fixed-input wrappers after the API split; then add a FIPS specification and impl = spec theorem. — CC

## Wave 2
- [~] T6' chapter-style rewrite `docs/tex/textbook_chapter_draft.tex` (definitions, constructions, figures, completeness + position-binding proofs); the 11 `\todo` marks are T7/T8 items. `scheme.tex` deleted 2026-08-26. — CC drafted, AZ reviews
- [~] T6 Instantiation section + encoding lemma — drafted; AZ reviews. — AZ
- [ ] T7 Definitions: syntax; completeness, binding, extractability, hiding. — AZ
- [ ] K4 `LevelState` split in `InternalLayerHasher` (prefix once per layer, (i,k) per vertex) → 2 compressions/vertex; bench-gated. — CC
- [ ] K5 differential SHA-256 compression test against an upstream implementation (dev-dependency only). — CC

- [x] K10 Merkle caps (2026-08-26, council-approved): cap width `C` in `Context`, validity `v_0 ≤ C` (capacity `C·N`), commitment = level-0 `Vec<Commitment>` (always, also for C = 1), verify checks `|cap| = v_0` and each top-of-path digest; cap fixed at 1 in the VC layer for now. Tex rewrite covers it (Definition, Instance, Validity lemma with factor C, Caps subsection + figure, cost paragraph).
## Wave 3
- [ ] T8 Theorems + paper proofs (needs T4, T6, T7). **Long pole.** — AZ
- [ ] L2 Lean: encoding-injectivity lemma over the fixed-input SHA-256 node encoding. — CC
- [ ] K7 README / docs/vocab.md / api.md refresh (stale: still describe `MTIHasher`). — CC

## Wave 4
- [ ] L3 Lean tree theorems — the 5 VC properties (needs T8, T4, L2, RandomOracle.lean stub replacement). — CC, AZ reviews
- [ ] L4 refinement proofs: K4 cached-prefix and K5 lanes = `hash_parts(enc(…))` (needs L1). — CC

## Wave 5 (optional, after T8)
- [ ] T9 figure (promotion + paths), worked n=19 example, cost analysis, notation table.

## Assessment gates for any hasher change (in order)
1. Security floor: 2λ-bit digest, injective fixed-width encoding, one DS mechanism (the separator), one-sentence reduction.
2. Cost: compressions/vertex vs. baseline 1; alloc-free; target ≤ 2 at a = 2 (`benches/vertex.rs`).
3. Correctness: official KATs + differential vs. upstream crate (dev-dep only) + per-count spec tests.
4. Verifiability: fixed arrays, no interior mutability, hax-extractable, spec'd in Lean.
5. Interop: an outsider recomputes a node from the tex's Instantiation section alone.
