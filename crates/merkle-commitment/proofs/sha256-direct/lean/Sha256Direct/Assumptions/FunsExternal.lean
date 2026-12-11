-- [ark_mc]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
import Aeneas
import CoreModels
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

-- The extraction names the standard blanket `impl TryFrom<U> for T where
-- U: Into<T>` `TryFromTUInfallible`, which the pinned CoreModels release does
-- not define. `Verification/Models.lean` proves that, where the code uses
-- it, this is CoreModels' own `TryFromUTInfallible.Blanket`.
namespace CoreModels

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
