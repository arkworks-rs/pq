import Sha256Direct.Verification.ZLeanMain
import Sha256Direct.Verification.BindingBound
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error

/-! # Binding of the extracted tree, as a SHA-256 collision

**A.** Two openings that the extracted `verify` accepts against one cap, and
that give different values at an index both query, yield two different
147-byte strings with the same fips-180-4-lean SHA-256 digest
(`SHS.SHA256.sha256`, commit `f30e5e2`, unmodified). Nothing is assumed about
SHA-256: the theorem is a reduction, and holds whatever the adversary is.

Route: `zmain.verify_z` turns each `Ok(true)` into z-lean's `ArkMc.verify …
= true` (commit `9a3b678`); `ArkMc.bound.colliding_paths_bounded` (z-lean's
`colliding_paths` with the child count bounded by the arity) gives two
different child lists of length at most 2 that one level hashes alike; z-lean's
`sha256Vertex_inj_children` makes the two vertices different; at most two
children make each vertex 147 bytes, where `fipsmain.sha256Bytes_fips` says
the extracted hash is FIPS SHA-256.

The conclusion mentions only `SHS.SHA256.sha256` and the bijection
`fipsz.toBits` (`fipsz.toBits_injective`, `fipsz.ofBits_toBits`). -/

namespace ark_mc.zmain
open hashers.sha256_byte_layout.collection commit_proof level_spec ov_main
open zconv

/-- The 83 separator bytes. -/
theorem le_length (w v : Nat) : (ArkMc.le w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [ArkMc.le, ih]

theorem sep_bytes_length (s : ArkMc.Sep) : s.bytes.length = 83 := by
  simp [ArkMc.Sep.bytes]

/-- A vertex with at most two 32-byte children is 147 bytes (`vertex_length`
for any child list the verifier can hash). -/
theorem vertex_length_le (s : ArkMc.Sep) (cs : List ArkMc.Id) (h : cs.length ≤ 2) :
    (ArkMc.sha256Vertex 32 2 s cs).length = 147 := by
  simp only [ArkMc.sha256Vertex, List.length_append, sep_bytes_length, ArkMc.flatten_length,
    List.length_replicate]
  omega

theorem map_bv_injective : Function.Injective (List.map (fun b : Std.U8 => b.bv)) :=
  List.map_injective_iff.mpr fun a b h => by cases a; cases b; cases h; rfl

theorem ofBytes_injective : Function.Injective ofBytes := fun a b h => by
  rw [← bytes_ofBytes a, h, bytes_ofBytes]

/-- **Binding as a SHA-256 collision.** On family F (the hypotheses of
`verify_z`), if `verify` returns `Ok(true)` for two openings against the same
cap, and an index occurs in both queries with different opened values, then
there are two different 147-byte strings with the same fips-180-4-lean
SHA-256 digest. -/
theorem binding_collision (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat)
    (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (cap : alloc.vec.Vec Digest) (len : Std.Usize) (hlen : len.val = 2 ^ d)
    (query₁ query₂ : Slice Std.Usize)
    (opening₁ opening₂ : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer)
    (h₁ : extraction.direct.verify config cap len query₁ opening₁ = ok (.Ok true))
    (h₂ : extraction.direct.verify config cap len query₂ opening₂ = ok (.Ok true))
    {i : Nat} {x y : Digest}
    (hx : (i, x) ∈ (query₁.val.map (·.val)).zip opening₁.values.val)
    (hy : (i, y) ∈ (query₂.val.map (·.val)).zip opening₂.values.val) (hxy : x ≠ y) :
    ∃ (u v : List (BitVec 8)) (hu : u.length = 147) (hv : v.length = 147), u ≠ v ∧
      SHS.SHA256.sha256 (fipsz.toBits u) (by rw [fipsz.toBits_length, hu]; decide) =
        SHS.SHA256.sha256 (fipsz.toBits v) (by rw [fipsz.toBits_length, hv]; decide) := by
  -- 1. Both runs are accepted by z-lean's `verify`.
  have acc : ∀ (q : Slice Std.Usize) (o : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer),
      extraction.direct.verify config cap len q o = ok (.Ok true) →
      ArkMc.verify (zcfg config d) (cap.val.map digest) len.val (q.val.map (·.val))
        (o.values.val.map digest) (o.coset.val.map fun l => (layerVal l).map digest) = true := by
    intro q o h
    have he := level_spec.eq_ok_of_spec (verify_z config d hd hfp hcap cap len hlen q o)
    rw [h] at he
    have hb := RustM.ok_injective he
    cases hb' : (ArkMc.verify (zcfg config d) (cap.val.map digest) len.val (q.val.map (·.val))
        (o.values.val.map digest) (o.coset.val.map fun l => (layerVal l).map digest))
    · rw [hb'] at hb; simp at hb
    · rfl
  have hx' : (i, digest x) ∈ (query₁.val.map (·.val)).zip (opening₁.values.val.map digest) := by
    rw [List.zip_map_right, List.mem_map]; exact ⟨_, hx, rfl⟩
  have hy' : (i, digest y) ∈ (query₂.val.map (·.val)).zip (opening₂.values.val.map digest) := by
    rw [List.zip_map_right, List.mem_map]; exact ⟨_, hy, rfl⟩
  -- 2. A level with two different, at most binary, child lists hashed alike.
  obtain ⟨L, hL, j, k, cs, cs', hne, hl, hle, heq⟩ :=
    ArkMc.bound.colliding_paths_bounded _ _ _ (acc _ _ h₁) (acc _ _ h₂) hx' hy'
      (fun e => hxy (digest_injective e))
  rw [zcfg, zlean.config] at hL
  obtain rfl := List.eq_of_mem_replicate hL
  simp only [ArkMc.sha256Level] at hle heq
  -- 3. The two vertices: different, 147 bytes each, same extracted digest.
  set s := (zcfg config d).sep len.val j k cs.length
  set U := ArkMc.sha256Vertex 32 2 s cs
  set V := ArkMc.sha256Vertex 32 2 s cs'
  have hUV : U ≠ V := fun e => hne (ArkMc.sha256Vertex_inj_children s hl e)
  have hU : (ofBytes U).length = 147 := by simp [ofBytes, U, vertex_length_le s cs hle]
  have hV : (ofBytes V).length = 147 := by
    simp [ofBytes, V, vertex_length_le s cs' (hl ▸ hle)]
  have hsha : sha256Bytes (ofBytes U) = sha256Bytes (ofBytes V) := by
    simp only [zconv.hash] at heq
    exact digest_injective heq
  -- 4. FIPS SHA-256 of the two.
  refine ⟨(ofBytes U).map (·.bv), (ofBytes V).map (·.bv), by simp [hU], by simp [hV],
    fun e => hUV (ofBytes_injective (map_bv_injective e)), ?_⟩
  have fU := fipsmain.sha256Bytes_fips' (ofBytes U) hU
  have fV := fipsmain.sha256Bytes_fips' (ofBytes V) hV
  rw [← fU, ← fV, hsha]

/-- The hypotheses can be met: they only ask for two accepted openings that
differ at a shared index, so the premise is a real disagreement (two honest
openings of one commitment agree at every shared index, by `open_z` and
`ArkMc.values`). The hypotheses on the configuration are those of `verify_z`
and `complete_z`, which `complete_z` shows hold together with `Ok(true)`. -/
example (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val) (msg : alloc.vec.Vec Digest) (hmsg : msg.val.length = 2 ^ d)
    (len : Std.Usize) (hlen : len.val = 2 ^ d) (query : Slice Std.Usize)
    (hne : query.val.map (·.val) ≠ []) (hs : (query.val.map (·.val)).Pairwise (· < ·))
    (hr : ∀ i ∈ query.val.map (·.val), i < 2 ^ d) :
    ∃ out opening, extraction.direct.verify config out len query opening = ok (.Ok true) := by
  obtain ⟨out, _, o, _, hv⟩ := complete_z config d hd hfp hcap msg hmsg query hne hs hr len hlen
  exact ⟨_, o, hv⟩

end ark_mc.zmain
