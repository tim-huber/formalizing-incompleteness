import Research.DerivedArithmeticCore
import Research.ExtensionBridge

/-!
Conditional incompleteness across supported histories of the derived arithmetic core.
All arithmetic witnesses are supplied by checked bodies in the initial environment.
Proofs may subsequently use any finite supported declaration history. The only
mathematical hypothesis is consistency of that entire extension system, not merely
of its initial environment. General native inductive admission is still outside
this system; this theorem does not assert full standard-Lean correspondence.
-/

open Lean4Lean FFL FFL.FirstOrder

namespace VibeMath.Research.DerivedArithmeticExtensions

open FiniteCertificates

private theorem present_of_all (names : List Lean.Name)
    (h : names.all (fun n => (lookupConstant DerivedArithmeticCore.objects n).isSome) = true) :
    ∀ n ∈ names, (environment DerivedArithmeticCore.objects).contains n := by
  intro n hn
  have present := List.all_eq_true.mp h n hn
  cases hc : lookupConstant DerivedArithmeticCore.objects n with
  | none => simp [hc] at present
  | some ci => exact ⟨ci, hc⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Every name protected by declaration renaming is installed in the derived base. -/
theorem protected_present : ∀ n ∈ AdmissionRenaming.protectedNames,
    (environment DerivedArithmeticCore.objects).contains n := present_of_all _ (by decide)

/-- All references in the stored base resolve there, so history renaming can fix it. -/
theorem support_present : ∀ n ∈ FiniteRenaming.support DerivedArithmeticCore.objects,
    (environment DerivedArithmeticCore.objects).contains n := present_of_all _ (by decide)

/-- The derived base supports combination of independently constructed histories. -/
theorem ready : HistoryAmalgamation.Ready DerivedArithmeticCore.objects :=
  ⟨protected_present, support_present⟩

/-- The logical interface and finite-support requirements are all constructed. -/
theorem context : ExtensionBridge.Context DerivedArithmeticCore.objects where
  toLogicalInterface := DerivedArithmeticCore.interface.toLogicalInterface
  ready := ready

/-- A proof may introduce any finite history of the supported safe declarations. -/
def Provable (p : VExpr) : Prop :=
  ExtensionArithmetic.Provable (environment DerivedArithmeticCore.objects) p

/-- No supported history extending this base yields a closed proof of false. -/
def Consistent : Prop := ¬ Provable LeanSyntax.falseExpr

/-- Consistency of all extensions implies consistency of the initial finite base. -/
theorem base_consistent (consistent : Consistent) : DerivedArithmeticCore.Consistent := by
  intro proof
  exact consistent ⟨[], _, .nil, proof⟩

/-- A well-typed arithmetic sentence is independent across every supported history,
assuming consistency of the whole extension system. No arithmetic axioms are added. -/
theorem independent_arithmetic (consistent : Consistent) :
    ∃ φ : ArithmeticSentence,
      (environment DerivedArithmeticCore.objects).HasType 0 []
        (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable (LeanSyntax.formula φ) ∧
      ¬ Provable (LeanSyntax.notExpr (LeanSyntax.formula φ)) := by
  apply ExtensionBridge.independent_arithmetic context _ consistent
  intro φ hφ
  exact ⟨[], _, .nil, DerivedArithmeticCore.arithmetic φ hφ⟩

/-- The supported extension system is incomplete, conditional only on its consistency. -/
theorem incomplete (consistent : Consistent) :
    (ExtensionArithmetic.system (environment DerivedArithmeticCore.objects)).Incomplete := by
  obtain ⟨φ, _, hp, hn⟩ := independent_arithmetic consistent
  exact ⟨LeanSyntax.formula φ, hp, hn⟩

end VibeMath.Research.DerivedArithmeticExtensions
