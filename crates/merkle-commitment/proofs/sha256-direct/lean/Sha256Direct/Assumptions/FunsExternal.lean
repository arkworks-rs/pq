-- [ark_mc]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
import Aeneas
import CoreModels
import Mathlib.Data.List.Destutter
import Sha256Direct.Extraction.Types
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open ark_mc

-- The pinned CoreModels release lacks these two usize operations. Restrict
-- each model to the concrete standard comparison used by the placement DP.
namespace CoreModels

def core.slice.Slice.sort_unstable (ord : core.cmp.Ord Std.Usize)
    (s : Slice Std.Usize) (_ : ord = core.Usize.Insts.CoreCmpOrd := by rfl) :
    RustM (Slice Std.Usize) :=
  ok ⟨s.val.mergeSort (fun x y => decide (x.val ≤ y.val)), by simpa using s.property⟩

def alloc.vec.Vec.dedup (eq : core.cmp.PartialEq Std.Usize Std.Usize)
    (v : alloc.vec.Vec Std.Usize) (_ : eq = core.Usize.Insts.CoreCmpPartialEqUsize := by rfl) :
    RustM (alloc.vec.Vec Std.Usize) :=
  let s : Slice Std.Usize := v
  ok ⟨s.val.destutter (· ≠ ·), (List.destutter_sublist ..).length_le.trans s.property⟩

def core.convert.TryFromTUInfallible.Blanket {T U : Type} (into : core.convert.Into T U) :
    core.convert.TryFrom U T core.convert.Infallible :=
  { try_from := fun t => do
      let value ← into.into t
      ok (.Ok value) }

end CoreModels

-- Bridge the Aeneas built-in Clone dictionary to the CoreModels dictionary
-- used by Vec::from_elem for () and (usize, usize).
def ark_mc.BuiltinClone (T : Type) : CoreModels.core.clone.Clone T where
  clone x := ok x
  clone_from _ x := ok x
