-- [ark_codes]: external types.
-- Seeded by hax from Extraction/TypesExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
--
-- The external types are the items `ReedSolomon` uses from other crates:
-- `Domain` and `Error` from ark-transforms, `RingElement` from ark-interop.
-- They come from the extraction of ark-transforms
-- (crates/transforms/proofs/subspace), which imports that of ark-interop;
-- their names (`ark_transforms.*`, `ark_interop.*`) are the ones this
-- extraction refers to.
import Aeneas
import CoreModels
import Subspace.Extraction.Types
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

