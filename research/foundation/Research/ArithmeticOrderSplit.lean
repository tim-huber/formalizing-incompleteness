import Research.ArithmeticSuccessorOrder

/-! Split a native non-strict inequality into equality or a successor inequality.
This is the bridge from Lean's inductive order to arithmetic's normalized order. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticOrderSplit

open NativeDeclarationData NatOrderProofs LogicalAdmission BetaTyping

set_option maxRecDepth 8000

/-- An inequality either starts at its endpoint or has room for one successor. -/
theorem le_split (n m : Nat) (h : Nat.le n m) : Eq n m ∨ Nat.le (Nat.succ n) m :=
  NatLeInduction.induction n (fun k => Eq n k ∨ Nat.le (Nat.succ n) k)
    (Or.inl (@Eq.refl Nat n))
    (fun k hk _ => Or.inr (ArithmeticSuccessorOrder.succ_le_succ n k hk)) m h

/-- Exported syntax of the split theorem, checked independently below. -/
def declaration : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticOrderSplit.le_split

/-- The normalized non-strict-order condition before unfolding strict order. -/
def condition (n m : VExpr) : VExpr := LeanSyntax.binary ``Or
  (EqualityRules.eqApp (.succ .zero) number n m) (le (successor n) m)
variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (successorLookup : env.constants ArithmeticSuccessorOrder.declaration.name =
      some ArithmeticSuccessorOrder.declaration.toVConstant)
    (inductionLookup : env.constants NatLeInduction.declaration.name =
      some NatLeInduction.declaration.toVConstant)

include nat succ leLookup eqLookup orLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup eqLookup reflLookup orLookup inlLookup inrLookup
    successorLookup inductionLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by
  beta_type

/-- Add the split theorem only after its proof body is checked. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticSuccessorOrder.objects declaration

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticSuccessorOrder.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl rfl rfl)
    (body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticSuccessorOrder.base_ordered

end VibeMath.Research.ArithmeticOrderSplit
