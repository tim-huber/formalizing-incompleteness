import Research.ClassicalBase
import Research.ClassicalInterface
import Research.ExtensionBridge

/-! Readiness of the fixed classical base for the separate extension-history
project. The fixed-core incompleteness theorem does not import this module.
The existing ClassicalBase theorem names are retained for clients. -/

open Lean4Lean

namespace VibeMath.Research.ClassicalBase

open FiniteCertificates

theorem protected_present : ∀ n ∈ AdmissionRenaming.protectedNames,
    (environment objects).contains n := by
  intro n hn
  obtain ⟨ci, hc⟩ := ClassicalInterface.protected_present n hn
  exact ⟨ci, extends_classical.constants hc⟩

private theorem present_of_all (names : List Lean.Name)
    (h : names.all (fun n => (lookupConstant objects n).isSome) = true) :
    ∀ n ∈ names, (environment objects).contains n := by
  intro n hn
  have present := List.all_eq_true.mp h n hn
  cases hc : lookupConstant objects n with
  | none => simp [hc] at present
  | some ci => exact ⟨ci, hc⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem support_present : ∀ n ∈ FiniteRenaming.support objects,
    (environment objects).contains n := present_of_all _ (by decide)

theorem ready : HistoryAmalgamation.Ready objects := ⟨protected_present, support_present⟩

theorem bridge_context : ExtensionBridge.Context objects where
  ready := ready
  ordered := base_ordered
  signature := arithmetic_signature
  logic := logic
  existsIntro := rfl
  existsElim := rfl

end VibeMath.Research.ClassicalBase
