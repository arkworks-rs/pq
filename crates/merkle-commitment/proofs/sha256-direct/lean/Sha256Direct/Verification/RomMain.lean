import Sha256Direct.Verification.RomConfig
import Sha256Direct.Verification.Transport
import Sha256Direct.Verification.FipsMain
import VectorCommitment.Instances.ArkMc.Implements
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error

/-! # The extracted verifier and z-lean's classical random-oracle contract

**B.** z-lean (commit `9a3b678`, unmodified) proves, in the **classical
random-oracle model**, that its canonical oracle verifier `ArkMc.romVerifier`
of an unsalted ark-mc configuration is position binding and extractable
(`ArkMc.arkMc_implements_non_hiding`). This file proves:

* `verify_rom`: the extracted `verify` returns exactly the verdict of z-lean's
  canonical verification program `ArkMc.romVerify` (the program of
  `romVerifier`) run with the oracle fixed to `shaBits`, the extracted
  SHA-256 behind bijections; `verify_rom_claim` says the same for a z-lean
  `Claim` and its `romVerifier`.
* `non_hiding_rom`: z-lean's theorem for that configuration, with its bounds.
* `shaBits_fips`: on every 147-byte input (every input the tree hashes),
  `shaBits` is fips-180-4-lean's `SHS.SHA256.sha256`.

Read together: the Rust verifier is the program z-lean's theorem is about,
with SHA-256 in place of the random oracle. That is security in the
classical random-oracle model, under the usual heuristic of modelling
SHA-256 as a random oracle; it says nothing about quantum adversaries. z-lean
proves its bounds for the canonical verifier only (`Rom/RomVerify.lean`). -/

namespace ark_mc.rom
open hashers.sha256_byte_layout.collection commit_proof level_spec ov_main
open zconv bitdigest VCContract

/-- `(rcfg config d).at shaBits` is `zcfg config d` with every digest
carried through `β`. -/
theorem related (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) :
    ArkMc.transport.Related β (zmain.zcfg config d) ((rcfg config d).at shaBits) where
  pid := rfl
  sid := rfl
  capWidth := rfl
  carry := rfl
  levels := by
    rw [at_levels, zcfg_levels]
    induction d with
    | zero => exact .nil
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ]
      exact .cons ⟨rfl, fun s cs => level_hash config k s cs⟩ ih

/-- **The extracted verifier is z-lean's canonical oracle verifier with the
oracle fixed to SHA-256.** On family F, for every cap, non-empty query and
opening with one salt per index, `verify` returns `Ok` of the verdict of
z-lean's program `ArkMc.romVerify` (what `romVerifier` runs) evaluated at the
oracle `shaBits`. The digests are carried to z-lean's 256-bit digests by
`β ∘ digest`. The empty query is excluded: the Rust rejects it, z-lean's
contract adapter `checkBatch` accepts it without verifying. -/
theorem verify_rom (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (cap : alloc.vec.Vec Digest) (len : Std.Usize) (hlen : len.val = 2 ^ d)
    (query : Slice Std.Usize) (opening : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer)
    (hne : query.val ≠ []) (hsalt : opening.salts.val.length = query.val.length) :
    extraction.direct.verify config cap len query opening =
      ok (.Ok (evalAt shaBits (ArkMc.romVerify (rcfg config d) (2 ^ d)
        (cap.val.map (β ∘ digest)) (query.val.map (·.val)) (opening.values.val.map (β ∘ digest))
        (opening.coset.val.map fun l => (layerVal l).map (β ∘ digest))))) := by
  rw [level_spec.eq_ok_of_spec (zmain.verify_z config d hd hfp hcap cap len hlen query opening),
    ArkMc.evalAt_romVerify, ArkMc.checkBatch]
  have hq : (query.val.map (·.val)).isEmpty = false := by
    cases h : query.val with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp only [hq, Bool.false_eq_true, ite_false, hsalt, decide_true, Bool.true_and, hlen]
  have e := ArkMc.transport.verify_map β _ _ (related config d) (cap.val.map digest) (2 ^ d)
    (query.val.map (·.val)) (opening.values.val.map digest)
    (opening.coset.val.map fun l => (layerVal l).map digest)
  simp only [List.map_map, Function.comp_def] at e ⊢
  rw [e]

/-- `verify_rom` for a z-lean `Claim` of the instance `romVerifier` is about:
when the Rust cap, indices, values and coset layers are the claim's (through
`β ∘ digest`, a bijection, so every claim has such Rust inputs) and the batch
is non-empty, the Rust verdict is `romVerifier`'s verdict at `shaBits`. -/
theorem verify_rom_claim (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hfp : config.floorplan.levels.val = List.replicate d (AdapterKey.Identity, HasherKey.binary))
    (hcap : 1 ≤ config.cap_width.val)
    (cm : List (ArkMc.Digest 256))
    (claim : Claim (ArkMc.instanceFor ((rcfg config d).at shaBits) (2 ^ d)))
    (cap : alloc.vec.Vec Digest) (len : Std.Usize) (hlen : len.val = 2 ^ d)
    (query : Slice Std.Usize) (opening : tree.open.Opening (alloc.vec.Vec Digest) Unit Layer)
    (hne : query.val ≠ []) (hsalt : opening.salts.val.length = query.val.length)
    (hcm : cap.val.map (β ∘ digest) = cm)
    (hqs : query.val.map (·.val) = claim.qs.val.map Fin.val)
    (hvs : opening.values.val.map (β ∘ digest) = claim.answers.toList)
    (hpf : (opening.coset.val.map fun l => (layerVal l).map (β ∘ digest)) = claim.proof) :
    extraction.direct.verify config cap len query opening =
      ok (.Ok (evalAt shaBits ((ArkMc.romVerifier (rcfg config d) (2 ^ d) shaBits).verify cm claim))) := by
  rw [verify_rom config d hd hfp hcap cap len hlen query opening hne hsalt, hcm, hqs, hvs, hpf]
  rfl

/-- **z-lean's classical random-oracle contract for this configuration.**
`ArkMc.arkMc_implements_non_hiding` instantiated at `rcfg config d` with
reference oracle `shaBits`: completeness, position binding with error
`q(q−1)/2^257`, and extractability with error `(q + capWidth)²·3/2^256`, for
every adversary of at most `q` distinct oracle queries, against
`romVerifier` with the oracle drawn uniformly. -/
theorem non_hiding_rom (config : hashers.sha256_byte_layout.Sha256Config) (d : Nat) (hd : 1 ≤ d)
    (hcap : 1 ≤ config.cap_width.val) (q : Nat) :
    NonHiding (ArkMc.romVerifier (rcfg config d) (2 ^ d) shaBits) q
      ((q : ENNReal) * (q - 1) / 2 ^ 257)
      (((q + config.cap_width.val : ENNReal) ^ 2 * 3) / 2 ^ 256) := by
  have hv : ((rcfg config d).at shaBits).valid (2 ^ d) = true := by
    rw [ArkMc.transport.valid_eq β (related config d)]
    exact zlean.config_valid _ _ _ _ _ hd hcap
  have h := ArkMc.arkMc_implements_non_hiding (rcfg config d) (2 ^ d) shaBits hv q
  rw [rcfg_maxArity config d hd] at h
  convert h using 2; norm_num [rcfg]

/-- **The oracle is FIPS SHA-256 on the tree's inputs.** On a 147-byte string
(every vertex the tree hashes: `zmain.vertex_length_le`), the bits of
`shaBits u` are the bits, most significant first, of fips-180-4-lean's
`SHS.SHA256.sha256` of `u`. -/
theorem shaBits_fips (u : List UInt8) (hu : u.length = 147) :
    (shaBits u).toList = fipsz.bvBits (SHS.SHA256.sha256 (fipsz.toBits (u.map UInt8.toBitVec))
      (by rw [fipsz.toBits_length, List.length_map, hu]; decide)) := by
  have hX : (ofBytes u).length = 147 := by simp [ofBytes, hu]
  have hin : (ofBytes u).map (·.bv) = u.map UInt8.toBitVec := by
    simp only [ofBytes, List.map_map]
    apply List.map_congr_left
    intro b _
    exact BitVec.eq_of_toNat_eq (ofU8_val b)
  have f := fipsmain.sha256Bytes_fips (ofBytes u) hX
  simp only [hin] at f
  have hout : (shaBits u).toList = fipsz.toBits (fips180.bytes (sha256Bytes (ofBytes u))) := by
    simp only [shaBits, zconv.hash, β, Equiv.coe_fn_mk, bits, List.Vector.toList_mk, byteBitsOf,
      digest_toList, zconv.bytes, fips180.bytes, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    exact BitVec.eq_of_toNat_eq (u8_toNat b)
  rw [hout, f]
  exact fipsz.toBits_ofBits _ (by simp [fipsz.bvBits_length])

end ark_mc.rom
