import Research.TraceComputability
import Research.GeneratedPackageFinite
import Research.GeneratedPackageLookups

/-! Check a finite batch of source headers before inserting any of them.
Each header has a numerical core trace for its actual type in the starting
environment. Freshness is checked during the subsequent chronological insertion.
This operation certifies headers only; it does not authorize arbitrary axioms.
-/

open Lean4Lean

namespace VibeMath.Research.HeaderCertificates

open CoreSteps FiniteCertificates GeneratedPackage

/-- A claimed sort for the header type and a numerical proof trace. -/
abbrev Certificate := VLevel × Nat

/-- Check the actual source type, in the original universe context. -/
def one (objects : List VObject) (ci : VConstant) (c : Certificate) : Bool :=
  TraceCertificates.checkCode objects ⟨ci.uvars, [], ci.type, ci.type, .sort c.1⟩ c.2

theorem one_sound {objects : List VObject} {ci : VConstant} {c : Certificate}
    (h : one objects ci c = true) : ci.WF (environment objects) :=
  ⟨c.1, (TraceCertificates.numerical_certificate_iff objects _).mp ⟨c.2, h⟩⟩

theorem one_complete {objects : List VObject} {ci : VConstant}
    (h : ci.WF (environment objects)) : ∃ c, one objects ci c = true := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨code, hc⟩ := (TraceCertificates.numerical_certificate_iff objects
    (⟨ci.uvars, [], ci.type, ci.type, .sort u⟩ : Judgment)).mpr hu
  exact ⟨(u, code), hc⟩

/-- Every source header needs exactly one certificate, all checked in the same preceding environment. -/
def check (objects : List VObject) : List (Lean.Name × VConstant) → List Certificate → Bool
  | [], cs => decide (cs = [])
  | h :: hs, c :: cs => one objects h.2 c && check objects hs cs
  | _ :: _, [] => false

theorem check_sound {objects : List VObject} {hs : List (Lean.Name × VConstant)} {cs : List Certificate}
    (h : check objects hs cs = true) : ∀ entry ∈ hs, entry.2.WF (environment objects) := by
  induction hs generalizing cs with
  | nil => simp
  | cons entry hs ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact one_sound hc
      · exact ih hr e he

theorem check_complete {objects : List VObject} {hs : List (Lean.Name × VConstant)}
    (h : ∀ entry ∈ hs, entry.2.WF (environment objects)) : ∃ cs, check objects hs cs = true := by
  induction hs with
  | nil => exact ⟨[], rfl⟩
  | cons entry hs ih =>
    obtain ⟨c, hc⟩ := one_complete (h entry (List.mem_cons_self ..))
    obtain ⟨cs, hcs⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    exact ⟨c :: cs, by simp [check, hc, hcs]⟩

theorem check_iff (objects : List VObject) (hs : List (Lean.Name × VConstant)) :
    (∃ cs, check objects hs cs = true) ↔ ∀ entry ∈ hs, entry.2.WF (environment objects) :=
  ⟨fun ⟨_, h⟩ => check_sound h, check_complete⟩

/-- Insert the batch only after its original types pass finite certificate checks. -/
def add (objects : List VObject) (hs : List (Lean.Name × VConstant)) (cs : List Certificate) :
    Option (List VObject) := if check objects hs cs then addHeadersFinite objects hs else none

theorem add_checked {objects objects' : List VObject} {hs : List (Lean.Name × VConstant)}
    {cs : List Certificate} (h : add objects hs cs = some objects') :
    check objects hs cs = true ∧ addHeadersFinite objects hs = some objects' := by
  unfold add at h
  split_ifs at h with hc
  exact ⟨hc, h⟩

/-- Certificate checking yields the chronological typing relation for every actual insertion. -/
theorem add_sound {objects objects' : List VObject} {hs : List (Lean.Name × VConstant)}
    {cs : List Certificate} (h : add objects hs cs = some objects') :
    TypedHeaders (environment objects) hs (environment objects') := by
  obtain ⟨hc, ha⟩ := add_checked h
  apply addHeaders_typed (check_sound hc)
  rw [← addHeadersFinite_correct, ha]
  rfl

theorem add_ordered {objects objects' : List VObject} {hs : List (Lean.Name × VConstant)}
    {cs : List Certificate} (h : add objects hs cs = some objects') (henv : (environment objects).Ordered) :
    (environment objects').Ordered := (add_sound h).ordered henv

/-- Every well-formed fresh source batch has certificates for its exact finite update. -/
theorem add_complete {objects objects' : List VObject} {hs : List (Lean.Name × VConstant)}
    (hw : ∀ entry ∈ hs, entry.2.WF (environment objects)) (ha : addHeadersFinite objects hs = some objects') :
    ∃ cs, add objects hs cs = some objects' := by
  obtain ⟨cs, hc⟩ := check_complete hw
  exact ⟨cs, by simp [add, hc, ha]⟩

end VibeMath.Research.HeaderCertificates
