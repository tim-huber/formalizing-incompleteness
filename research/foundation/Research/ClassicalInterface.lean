import Research.ClassicalAxioms
import Research.HistoryAmalgamation

/-!
Concrete readiness of the finite initial interface: all privileged names and
every dependency occurring in its stored objects are present. This enables
history amalgamation for the completed rules; full inductive admission remains
separate. ClassicalBase extends this interface with the checked Classical.em derivation.
-/

open Lean4Lean

namespace VibeMath.Research.ClassicalInterface

open ClassicalAxioms

private theorem present_of_all (names : List Lean.Name)
    (h : names.all (fun n => (FiniteCertificates.lookupConstant objects n).isSome) = true) :
    ∀ n ∈ names, (FiniteCertificates.environment objects).contains n := by
  intro n hn
  have present := List.all_eq_true.mp h n hn
  cases hc : FiniteCertificates.lookupConstant objects n with
  | none => simp [hc] at present
  | some ci => exact ⟨ci, hc⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem protected_present : ∀ n ∈ AdmissionRenaming.protectedNames,
    (FiniteCertificates.environment objects).contains n :=
  present_of_all _ (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem support_present : ∀ n ∈ FiniteRenaming.support objects,
    (FiniteCertificates.environment objects).contains n :=
  present_of_all _ (by decide)

theorem ready : HistoryAmalgamation.Ready objects := ⟨protected_present, support_present⟩

end VibeMath.Research.ClassicalInterface
