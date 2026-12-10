import Sha256Direct.Verification.OpenVerifyComplete
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.unusedSimpArgs false

/-! # `extraction::direct::open` and `verify` equal the specification

Family F (as `commit_proof.commit_spec`). Main theorems: `open_spec`,
`verify_spec`, `commit_open_verify_complete`. -/

namespace ark_mc.ov_main
open hashers.sha256_byte_layout.collection commit_proof level_spec

/-- `Vec<[u8; 32]>::clone` returns its argument. -/
theorem vec_digest_clone_eq (v : alloc.vec.Vec Digest) :
    alloc.vec.Vec.Insts.CoreCloneClone.clone
      (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) v = ok v := by
  have h := layer_clone_eq (.Digests v)
  unfold Layer.Insts.CoreCloneClone.clone at h
  simp only at h
  cases hc : alloc.vec.Vec.Insts.CoreCloneClone.clone
      (core.Array.Insts.CoreCloneClone 32#usize core.U8.Insts.CoreCloneClone) v with
  | ok w =>
    rw [hc] at h
    simp only [bind_tc_ok] at h
    have : Layer.Digests w = Layer.Digests v := by injection h
    injection this with h'
    rw [h']
  | fail e => rw [hc] at h; cases h
  | div => rw [hc] at h; cases h

end ark_mc.ov_main
