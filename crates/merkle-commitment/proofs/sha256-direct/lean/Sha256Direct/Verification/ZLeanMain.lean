import Sha256Direct.Verification.OpenVerify
import Sha256Direct.Verification.ZOpenVerify
import Sha256Direct.Verification.FipsMain
import VectorCommitment.Instances.ArkMc.Spec.Contract
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The extracted SHA-256 tree against z-lean's ArkMc specification

The final theorems of this project. On the specification side they mention
only definitions of z-lean (package `sumcheck`, commit
`9a3b678842b359ad00c875cb9472db87aa11a143`, unmodified): `ArkMc.commit`,
`ArkMc.openProof`, `ArkMc.values`, `ArkMc.verify`, `ArkMc.sha256Level`,
`ArkMc.Config`, `ArkMc.complete`, `ArkMc.contract_complete`. The glue is a
pair of bijections between the extracted types and z-lean's (`zconv.digest`
on 32-byte digests, `zconv.bytes` on bytes; `zconv.digest_bijective`).

**Family F**, as in `commit_proof.commit_spec`: a `Sha256Config` whose
floorplan has `d ≥ 1` binary levels (`hfp`) and cap width at least 1, on a
message of exactly `2^d` digests. `zcfg config d` is z-lean's configuration
of that tree: `d` levels of `ArkMc.sha256Level` with arity 2, hash
`sha256Bytes` (the extracted SHA-256, proved equal to fips-180-4-lean's
`SHS.SHA256.sha256` on every input it is applied to: `FipsMain.lean`), no
carries, the config's protocol and session ids and cap width.

How the Rust and z-lean differ, and how the statements handle it:

* A Rust `Opening` also carries one salt per queried index (`()` for this
  unsalted tree) and `verify` rejects a salt count different from the query
  length; z-lean's `verify` has no salts. `verify_z` states the Rust verdict
  as `salts.length = query.length && ArkMc.verify …`.
* Rust `open` takes the trapdoor from the caller; z-lean's `openProof`
  recomputes the tree from the message. `open_z` is stated for the trapdoor
  `commit` returned.
* Rust `open` returns `Err(InvalidQuery)` for an empty, unsorted or
  out-of-range query (`open_invalid_z`); z-lean's `openProof` is total, and
  its `verify` rejects such a query.

The intermediate local definitions (`commit_spec.*`, `ov_spec.*`) appear only
inside the proofs. -/

namespace ark_mc.zmain
open hashers.sha256_byte_layout.collection commit_proof level_spec ov_main
open zconv

/-- z-lean's configuration of the tree a family-F `Sha256Config` describes. -/
def zcfg (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) : ArkMc.Config ArkMc.Id :=
  zlean.config sha256Bytes config.protocol_id config.session_id d config.cap_width.val

/-- **Commit.** `extraction::direct::commit` returns `Ok`, and its cap and
trapdoor are z-lean's `ArkMc.commit` of the message. z-lean's trapdoor lists
the message first and the cap last; the Rust trapdoor omits the message. -/
theorem commit_z (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) :
    extraction.direct.commit config (.Digests msg) ⦃ r => ∃ out, r = .Ok out ∧
      ArkMc.commit (zcfg config d) (msg.val.map digest) =
        (out.commitment.val.map digest,
          (msg.val :: out.trapdoor.layers.val.map layerVal).map (·.map digest)) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (commit_proof.commit_spec config d hd hfp hcap msg hmsg)
  rintro r ⟨out, rfl, hc, ht⟩
  refine ⟨out, rfl, ?_⟩
  rw [zcfg, zlean.commit_eq _ _ _ _ _ _ hmsg, hc, ht]

/-- z-lean's conditions on a batch (those of `ArkMc.complete`) are the
extracted code's query check. -/
theorem valid_iff (q : Slice Std.Usize) (d : Nat) :
    ov_spec.validQuery (q.val.map (·.val)) (2 ^ d) = true ↔
      q.val.map (·.val) ≠ [] ∧ (q.val.map (·.val)).Pairwise (· < ·) ∧
        ∀ i ∈ q.val.map (·.val), i < 2 ^ d :=
  zlean.validQuery_iff _ _

/-- **Open.** For the trapdoor `commit` returned and a batch meeting z-lean's
conditions, `extraction::direct::open` returns `Ok`, with z-lean's
`ArkMc.values` and `ArkMc.openProof`, and one salt per index. -/
theorem open_z (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) (query : Slice Std.Usize)
    (hne : query.val.map (·.val) ≠ []) (hs : (query.val.map (·.val)).Pairwise (· < ·))
    (hr : ∀ i ∈ query.val.map (·.val), i < 2 ^ d) :
    ∃ out, extraction.direct.commit config (.Digests msg) = ok (.Ok out) ∧
      ∃ o, extraction.direct.open config msg out.trapdoor query = ok (.Ok o) ∧
        o.values.val.map digest = ArkMc.values (msg.val.map digest) (query.val.map (·.val)) ∧
        o.coset.val.map (fun l => (layerVal l).map digest) =
          ArkMc.openProof (zcfg config d) (msg.val.map digest) (query.val.map (·.val)) ∧
        o.salts.val.length = query.val.length := by
  have hq := (valid_iff query d).mpr ⟨hne, hs, hr⟩
  set ids := config.protocol_id.val ++ config.session_id.val
  obtain ⟨c, hc, out, rfl, hcm, hlay⟩ :=
    exists_of_spec (commit_proof.commit_spec config d hd hfp hcap msg hmsg)
  refine ⟨out, hc, ?_⟩
  have hok := ov_main.trapdoorOk_of_commit sha256Bytes ids d msg.val hmsg out.trapdoor.layers.val hlay
  obtain ⟨o, ho, hor⟩ := exists_of_spec (open_spec config d hd hfp hcap msg hmsg out.trapdoor query)
  unfold OpenResult at hor
  rw [if_pos hq, if_pos hok] at hor
  obtain ⟨opening, rfl, hv, hsl, hcs⟩ := hor
  obtain ⟨hzo, hzv⟩ := zlean.open_eq sha256Bytes config.protocol_id config.session_id d
    config.cap_width.val hd msg.val hmsg (query.val.map (·.val)) hq
  refine ⟨opening, ho, ?_, ?_, hsl⟩
  · rw [hzv, hv, hlay]
  · rw [zcfg, hzo]
    erw [← hlay, ← hcs]
    simp [List.map_map]

/-- **Open, invalid batch.** For a batch that fails z-lean's conditions,
`extraction::direct::open` returns `Err(InvalidQuery)`, whatever the trapdoor.
(z-lean's `openProof` is total; its `verify` rejects such a batch.) -/
theorem open_invalid_z (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d)
    (trapdoor : tree.output.Trapdoor Unit Layer) (query : Slice Std.Usize)
    (hbad : ¬ (query.val.map (·.val) ≠ [] ∧ (query.val.map (·.val)).Pairwise (· < ·) ∧
        ∀ i ∈ query.val.map (·.val), i < 2 ^ d)) :
    extraction.direct.open config msg trapdoor query = ok (.Err .InvalidQuery) := by
  have hq : ¬ ov_spec.validQuery (query.val.map (·.val)) (2 ^ d) = true :=
    fun h => hbad ((valid_iff query d).mp h)
  obtain ⟨r, hr, hor⟩ := exists_of_spec (open_spec config d hd hfp hcap msg hmsg trapdoor query)
  unfold OpenResult at hor
  rw [if_neg hq] at hor
  rw [hr, hor]

/-- The extracted verdict with a salt count is the salt check and the verdict
at a salt count equal to the query length. -/
private theorem ov_verify_salts (H : List Std.U8 → Digest) (ids : List Std.U8) (d : Nat)
    (cap : List Digest) (n : Nat) (q : List Nat) (values : List Digest) (ns : Nat)
    (coset : List (List Digest)) :
    ov_spec.verify H ids d cap n q values ns coset =
      (decide (ns = q.length) && ov_spec.verify H ids d cap n q values q.length coset) := by
  by_cases h : ns = q.length
  · subst h; simp
  · simp [ov_spec.verify, h]

/-- **Verify.** For the claimed length `2^d` and **every** cap, batch and
opening, malformed ones included, `extraction::direct::verify` returns `Ok`
of: one salt per index, and z-lean's `ArkMc.verify`. -/
theorem verify_z (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (cap : alloc.vec.Vec Digest) (len : Std.Usize) (hlen : len.val = 2 ^ d)
    (query : Slice Std.Usize) (opening : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer) :
    extraction.direct.verify config cap len query opening ⦃ r =>
      r = .Ok (decide (opening.salts.val.length = query.val.length) &&
        ArkMc.verify (zcfg config d) (cap.val.map digest) len.val (query.val.map (·.val))
          (opening.values.val.map digest) (opening.coset.val.map fun l => (layerVal l).map digest)) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (verify_spec config d hd hfp hcap cap len hlen query opening)
  intro r hr
  have hcs : (opening.coset.val.map fun l => (layerVal l).map digest) =
      (opening.coset.val.map layerVal).map (·.map digest) := by simp
  rw [hr, ov_verify_salts, hlen, zcfg, hcs,
    zlean.verify_eq sha256Bytes config.protocol_id config.session_id d config.cap_width.val hd hcap]
  simp

/-- **Round trip, from z-lean's completeness.** On family F, `commit`
succeeds; `open` of any batch meeting z-lean's conditions, with the trapdoor
`commit` returned, succeeds; and `verify` of that opening against the cap at
length `2^d` returns `Ok(true)`. The `true` is z-lean's `ArkMc.complete`. -/
theorem complete_z (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d) (query : Slice Std.Usize)
    (hne : query.val.map (·.val) ≠ []) (hs : (query.val.map (·.val)).Pairwise (· < ·))
    (hr : ∀ i ∈ query.val.map (·.val), i < 2 ^ d) (len : Std.Usize) (hlen : len.val = 2 ^ d) :
    ∃ out, extraction.direct.commit config (.Digests msg) = ok (.Ok out) ∧
      ∃ opening, extraction.direct.open config msg out.trapdoor query = ok (.Ok opening) ∧
        extraction.direct.verify config out.commitment len query opening = ok (.Ok true) := by
  obtain ⟨out, hc, o, ho, hv, hcs, hsl⟩ := open_z config d hd hfp hcap msg hmsg query hne hs hr
  refine ⟨out, hc, o, ho, ?_⟩
  obtain ⟨c, hc', out', rfl, hz⟩ := exists_of_spec (commit_z config d hd hfp hcap msg hmsg)
  rw [hc] at hc'
  have hoo : core.result.Result.Ok out = core.result.Result.Ok out' := RustM.ok_injective hc'
  cases hoo
  obtain ⟨r, hr', hrv⟩ := exists_of_spec (verify_z config d hd hfp hcap out.commitment len hlen query o)
  rw [hr', hrv, hsl, hv, hcs, hlen]
  have hcap' : out.commitment.val.map digest = (ArkMc.commit (zcfg config d) (msg.val.map digest)).1 := by
    rw [hz]
  have hn : (msg.val.map digest).length = 2 ^ d := by simp [hmsg]
  have hvalid : (zcfg config d).valid (msg.val.map digest).length = true := by
    rw [hn]; exact zlean.config_valid _ _ _ _ _ hd hcap
  have := ArkMc.complete (zcfg config d) (msg.val.map digest) (query.val.map (·.val)) hvalid hne hs
    (by intro i hi; rw [hn]; exact hr i hi)
  rw [hn] at this
  simp [hcap', this]

/-- **z-lean's completeness contract** (`VCContract.Complete`) holds for the
configuration `zcfg config d` that `commit_z`, `open_z` and `verify_z` show
the extracted code computes: an instance of z-lean's `contract_complete`. -/
theorem contract_complete_z (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat)
    (hd : 1 ≤ d) (hcap : 1 ≤ config.cap_width.val) :
    VCContract.Complete (ArkMc.instanceFor (zcfg config d) (2 ^ d)) :=
  ArkMc.contract_complete _ _ (zlean.config_valid _ _ _ _ _ hd hcap)

/-! ## The hash in `zcfg` is fips-180-4-lean's SHA-256 -/

/-- Every byte string z-lean's configuration `zcfg config d` hashes (a vertex:
separator and two children) is 147 bytes long. -/
theorem vertex_length (config : hashers.sha256_byte_layout.Sha256Config) (d n level index : Nat)
    (l r : Digest) :
    (ofBytes (ArkMc.sha256Vertex 32 2 ((zcfg config d).sep n level index 2) [digest l, digest r])).length
      = 147 := by
  rw [zcfg, zlean.vertex_bytes, ofBytes_bytes]
  simp [commit_spec.nodeInput, commit_spec.le]

/-- On every vertex z-lean's configuration `zcfg config d` hashes, its level
hash is the extracted `sha256Bytes` of the vertex bytes, which is
fips-180-4-lean's `SHS.SHA256.sha256` of them (`fipsmain.sha256Bytes_fips`). -/
theorem level_hash_fips (config : hashers.sha256_byte_layout.Sha256Config) (d n level index : Nat)
    (l r : Digest) :
    let x := ofBytes (ArkMc.sha256Vertex 32 2 ((zcfg config d).sep n level index 2) [digest l, digest r])
    (ArkMc.sha256Level (zconv.hash sha256Bytes) 2).hash ((zcfg config d).sep n level index 2)
        [digest l, digest r] = digest (sha256Bytes x) ∧
      fips180.bytes (sha256Bytes x) =
        fipsz.digestToBytes (SHS.SHA256.sha256 (fipsz.toBits (x.map (·.bv)))
          (by rw [fipsz.toBits_length, List.length_map]
              exact (congrArg (8 * ·) (vertex_length config d n level index l r)).trans_lt (by decide))) := by
  intro x
  exact ⟨rfl, fipsmain.sha256Bytes_fips x (vertex_length config d n level index l r)⟩

/-- The batch hypotheses can be met: `[0]` with `d = 1`. (The config and
message hypotheses are met by `commit_proof.commit_spec`'s example.) -/
example : ∃ query : Slice Std.Usize, query.val.map (·.val) ≠ [] ∧
    (query.val.map (·.val)).Pairwise (· < ·) ∧ ∀ i ∈ query.val.map (·.val), i < 2 ^ 1 :=
  ⟨Slice.from [0#usize] (by simp; scalar_tac), by simp, by simp, by simp⟩

end ark_mc.zmain
