import Research.ArithmeticAxiomCore
import Research.ClassicalBaseExtensions

/-!
# Incompleteness across checked declaration histories

The starting environment is exactly `ArithmeticAxiomCore.objects`, including
its eighteen explicit object-arithmetic axioms. Proofs may extend that base by
any finite history of `SafeAdmission.Step`, including the generated one-field
wrapper and recursive unary schemas, definitions, opaque declarations, and checked examples.

All interface, arithmetic, enumeration, and history-combination obligations are
supplied. The sole remaining hypothesis is consistency of this EXTENSION
system. Consistency of the initial environment alone is not substituted for it.
This neither establishes that consistency nor covers general Lean inductives.
-/

open Lean4Lean FFL FFL.FirstOrder

namespace VibeMath.Research.ArithmeticAxiomExtensions

open FiniteCertificates

/-- Every privileged name is already present in the fixed starting environment. -/
theorem protected_present : ∀ n ∈ AdmissionRenaming.protectedNames,
    (environment ArithmeticAxiomCore.objects).contains n := by
  intro n hn
  obtain ⟨ci, hc⟩ := ClassicalBase.protected_present n hn
  exact ⟨ci, ArithmeticAxiomCore.extends_classical.constants hc⟩

private theorem present_of_all (names : List Lean.Name)
    (h : names.all (fun n => (lookupConstant ArithmeticAxiomCore.objects n).isSome) = true) :
    ∀ n ∈ names, (environment ArithmeticAxiomCore.objects).contains n := by
  intro n hn
  have present := List.all_eq_true.mp h n hn
  cases hc : lookupConstant ArithmeticAxiomCore.objects n with
  | none => simp [hc] at present
  | some ci => exact ⟨ci, hc⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Every name referenced anywhere in the fixed interface is already installed,
so private renaming can preserve the entire interface. -/
theorem support_present : ∀ n ∈ FiniteRenaming.support ArithmeticAxiomCore.objects,
    (environment ArithmeticAxiomCore.objects).contains n := present_of_all _ (by decide)

/-- The exact finite arithmetic base meets the history-combination requirements. -/
theorem ready : HistoryAmalgamation.Ready ArithmeticAxiomCore.objects :=
  ⟨protected_present, support_present⟩

/-- All initial-interface obligations are proved for the fixed arithmetic base. -/
theorem context : ExtensionBridge.Context ArithmeticAxiomCore.objects where
  toLogicalInterface := ArithmeticAxiomCore.interface.toLogicalInterface
  ready := ready

/-- A proof may use any finite checked declaration history extending the fixed base,
including fresh wrapper types and later definitions using them. -/
def Provable (p : VExpr) : Prop :=
  ExtensionArithmetic.Provable (environment ArithmeticAxiomCore.objects) p

/-- No permitted finite extension history yields a closed proof of false. This is
an explicit hypothesis, stronger in scope than consistency of the base alone. -/
def Consistent : Prop := ¬ Provable LeanSyntax.falseExpr

/-- A well-typed arithmetic sentence remains undecidable across all permitted
finite declaration histories. Consistency is the only hypothesis. -/
theorem independent_arithmetic (consistent : Consistent) :
    ∃ φ : ArithmeticSentence,
      (environment ArithmeticAxiomCore.objects).HasType 0 []
        (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable (LeanSyntax.formula φ) ∧
      ¬ Provable (LeanSyntax.notExpr (LeanSyntax.formula φ)) := by
  apply ExtensionBridge.independent_arithmetic context _ consistent
  intro φ hφ
  exact ⟨[], _, .nil, ArithmeticAxiomCore.arithmetic φ hφ⟩

/-- Conditional incompleteness of the specified extensible system, with every
construction supplied and the extension-system consistency assumption explicit. -/
theorem incomplete (consistent : Consistent) :
    (ExtensionArithmetic.system (environment ArithmeticAxiomCore.objects)).Incomplete := by
  obtain ⟨φ, _, hp, hn⟩ := independent_arithmetic consistent
  exact ⟨LeanSyntax.formula φ, hp, hn⟩

end VibeMath.Research.ArithmeticAxiomExtensions
