import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The hand-written models agree with CoreModels

`Assumptions/FunsExternal.lean` holds two definitions that the pinned
CoreModels release lacks under the name the extraction emits. This file shows
each is what CoreModels itself says, so neither adds an assumption of its own. -/
namespace ark_mc.models

/-- The blanket `TryFrom` the extraction emits, at an `Into` that itself comes
from a `From` (the only way the extracted code builds one), is CoreModels' own
blanket `TryFrom` for that `From`. -/
theorem tryFrom_blanket_eq {T U : Type} (F : core.convert.From U T) :
    core.convert.TryFromTUInfallible.Blanket (core.convert.Into.Blanket F) =
      core.convert.TryFromUTInfallible.Blanket F := rfl

/-- `BuiltinClone` clones as CoreModels clones a `usize`: by returning it.
(`()` and `(usize, usize)`, the two types it is used at, have no CoreModels
`Clone` instance to compare with; both are `Copy` in Rust.) -/
theorem builtinClone_usize (x : Std.Usize) :
    (BuiltinClone Std.Usize).clone x = core.Usize.Insts.CoreCloneClone.clone x := rfl

end ark_mc.models
