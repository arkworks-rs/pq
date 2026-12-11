import Sha256Direct.Extraction
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/-! # The commit level loop, over an abstract layer backend

Generic in the `LayerBackend` instance: the pure fold `spec.hashLevels` and the
specs of `tree::arrivals_at` and `lower_width` (no lower layers). The loop
itself is proved in `Commit.lean`. -/

namespace ark_mc.commitloop

/-! ## Pure specification of the level loop (no carries) -/

namespace spec

/-- `⌈w / a⌉` written as Rust computes `parent_count`:
`w / a + usize::from(w % a != 0)`. -/
def ceilDiv (w a : Nat) : Nat := w / a + (if w % a = 0 then 0 else 1)

/-- Hash levels `l - 1` down to `0`, starting from the arrivals `prev` of
width `w` at level `l - 1`. Each level `k` hashes the previous layer with
key pair `levels[k]` under separator `sepAt k` into `⌈w / arities[k]⌉`
digests. Returns the produced layers, bottom (level `l - 1`) first. Indices
out of range end the list (they do not occur when the lists have length at
least `l`). -/
def hashLevelsFrom {AK HK L : Type} {N : Std.Usize}
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (sepAt : Nat → core_1.separator.Separator N)
    (levels : List (AK × HK)) (arities : List Std.Usize) : Nat → L → Nat → List L
  | 0, _, _ => []
  | l + 1, prev, w =>
    match levels[l]?, arities[l]? with
    | some (a, h), some ar =>
      let next := hashRange a h prev w (sepAt l)
      next :: hashLevelsFrom hashRange sepAt levels arities l next (ceilDiv w ar.val)
    | _, _ => []

/-- All levels, from the bottom (`levels.length - 1`, whose arrivals are the
message of width `width`) to the top (level 0). -/
def hashLevels {AK HK L : Type} {N : Std.Usize}
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (sepAt : Nat → core_1.separator.Separator N)
    (levels : List (AK × HK)) (arities : List Std.Usize) (message : L) (width : Nat) :
    List L :=
  hashLevelsFrom hashRange sepAt levels arities levels.length message width

theorem hashLevelsFrom_length {AK HK L : Type} {N : Std.Usize}
    (hashRange : AK → HK → L → Nat → core_1.separator.Separator N → L)
    (sepAt : Nat → core_1.separator.Separator N)
    (levels : List (AK × HK)) (arities : List Std.Usize) :
    ∀ (l : Nat) (prev : L) (w : Nat), l ≤ levels.length → l ≤ arities.length →
      (hashLevelsFrom hashRange sepAt levels arities l prev w).length = l
  | 0, _, _, _, _ => rfl
  | l + 1, prev, w, h1, h2 => by
    simp only [hashLevelsFrom, List.getElem?_eq_getElem (show l < levels.length by omega),
      List.getElem?_eq_getElem (show l < arities.length by omega)]
    simp [hashLevelsFrom_length hashRange sepAt levels arities l _ _ (by omega) (by omega)]

end spec


/-- `Slice::last` in the hax core models. -/
theorem slice_last_spec {T : Type} (s : Slice T) :
    core.slice.Slice.last s ⦃ r => r = s.val.getLast? ⦄ := by
  unfold core.slice.Slice.last core.slice.Slice.is_empty core.slice.Slice.len
    rust_primitives.slice.slice_length rust_primitives.slice.slice_index
  simp only [bind_tc_ok, bind_ok, decide_eq_true_eq]
  split
  · rename_i h
    have : s.val = [] := by
      apply List.eq_nil_of_length_eq_zero; scalar_tac
    simp [WP.spec_ok, this]
  · rename_i h
    have hne : s.val.length ≠ 0 := by
      intro h'; apply h; scalar_tac
    step as ⟨ i1, hi1 ⟩
    step as ⟨ t, ht ⟩
    rename_i hx
    have hi : i1.val = s.val.length - 1 := by scalar_tac
    rw [hx, List.getLast?_eq_getElem?]
    simp [hi]

theorem arrivals_at_spec {L : Type} (carried : core.option.Option L) (completed : Slice L)
    (message : L) :
    tree.tree.arrivals_at carried completed message ⦃ r =>
      r = match carried with
        | .Some x => x
        | .None => completed.val.getLast?.getD message ⦄ := by
  unfold tree.tree.arrivals_at
  match carried with
  | .some x => simp [WP.spec_ok]
  | .none =>
    step with slice_last_spec as ⟨ o, ho ⟩
    revert ho; cases o <;> intro ho <;> simp [WP.spec_ok, ← ho]

/-- `lower_width` with no precomputed lower layers returns the message length
(the only call `commit_direct` makes). -/
theorem lower_width_empty_spec {B AK HK L : Type} {N : Std.Usize}
    (inst : core_1.layer_backend.LayerBackend B AK HK L N) (backend : B)
    (lower : Slice L) (flags : Slice Bool) (shape : Slice (Std.Usize × Std.Usize))
    (message_len : Std.Usize) (hlower : lower.val = []) :
    tree.commit.lower_width inst backend lower flags shape message_len ⦃ r =>
      r = .Ok message_len ⦄ := by
  unfold tree.commit.lower_width tree.commit.lower_width_loop
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
  refine loop.spec_decr_nat (fun _ => 0) (fun p => p = (message_len, 0#usize)) _ _ _ ?_ rfl
  · rintro ⟨w, d⟩ hinv
    simp only [Prod.mk.injEq] at hinv
    obtain ⟨hw, hd⟩ := hinv
    unfold tree.commit.lower_width_loop.body
    have h0 : ¬ (d < Slice.len lower) := by
      have : (Slice.len lower).val = 0 := by simp [Slice.len, hlower]
      scalar_tac
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_tc_ok, bind_ok]
    split
    · exact absurd ‹_› h0
    · simp [WP.spec_ok, hw]

theorem from_bool_spec (b : Bool) :
    core.Usize.Insts.CoreConvertFromBool.from b ⦃ r => r.val = if b then 1 else 0 ⦄ := by
  unfold core.Usize.Insts.CoreConvertFromBool.from
  match b with
  | true => simp [WP.spec_ok]
  | false => simp [WP.spec_ok]

/- `hash_levels` and `commit_direct` themselves are proved in `Commit.lean`
(`hash_levels_spec_bounded`, `commit_direct_spec_bounded`), with the backend
hypotheses required only for the widths the loop reaches: the unguarded versions
are false for the SHA-256 backend, which overflows near `usize::MAX`. -/

end ark_mc.commitloop
