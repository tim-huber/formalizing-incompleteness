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
/-- Newest-first context: inequality, upper bound, lower bound. -/
def context : List VExpr := [le (.bvar 1) (.bvar 0), number, number]
/-- Induct on the upper endpoint of the inequality being split. -/
def motive : VExpr := .lam number (condition (.bvar 3) (.bvar 0))
/-- The successor branch uses monotonicity on the original inequality. -/
def stepValue : VExpr := .lam number (.lam (le (.bvar 3) (.bvar 0))
  (.lam (condition (.bvar 4) (.bvar 1))
    (.app (.app (.app (.const ``Or.inr [])
      (EqualityRules.eqApp (.succ .zero) number (.bvar 5) (successor (.bvar 2))))
      (le (successor (.bvar 5)) (successor (.bvar 2))))
      (.app (.app (.app (.const ArithmeticSuccessorOrder.declaration.name [])
        (.bvar 5)) (.bvar 2)) (.bvar 1)))))
/-- The induction minor premise before reducing the predicate applications. -/
def stepType : VExpr := .forallE number (.forallE (le (.bvar 3) (.bvar 0))
  (.forallE (.app motive.lift.lift (.bvar 1))
    (.app (motive.liftN 3) (successor (.bvar 2)))))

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

include nat succ leLookup eqLookup orLookup inrLookup successorLookup in
private theorem step_typed : env.HasType 0 context stepValue stepType := by
  have raw : env.HasType 0 context stepValue
      (.forallE number (.forallE (le (.bvar 3) (.bvar 0))
        (.forallE (condition (.bvar 4) (.bvar 1))
          (condition (.bvar 5) (successor (.bvar 2)))))) := by beta_type
  refine convert (u := .zero) raw ?_
  refine forall_prop_eq (u := .succ .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) ?_ ?_
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

include nat succ leLookup eqLookup reflLookup orLookup inlLookup inrLookup
    successorLookup inductionLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 context (.const NatLeInduction.declaration.name [])
      (NatLeInduction.declaration.type.instL []) := by beta_type
  have hn := VEnv.HasType.app (a := .bvar 2) hc (by beta_type)
  have hp := VEnv.HasType.app (a := motive) hn (by beta_type)
  have hz := VEnv.HasType.app (a := .app (.app (.app (.const ``Or.inl [])
      (EqualityRules.eqApp (.succ .zero) number (.bvar 2) (.bvar 2)))
      (le (successor (.bvar 2)) (.bvar 2)))
      (.app (.app (.const ``Eq.refl [.succ .zero]) number) (.bvar 2))) hp (by beta_type)
  have hs := VEnv.HasType.app hz
    (step_typed nat succ leLookup eqLookup orLookup inrLookup successorLookup)
  have hm := VEnv.HasType.app (a := .bvar 1) hs (by beta_type)
  have hh := VEnv.HasType.app (a := .bvar 0) hm (by beta_type)
  exact convert hh (VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type))

/-- Add the split theorem only after its proof body is checked. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticSuccessorOrder.objects declaration

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticSuccessorOrder.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl rfl rfl)
    (body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticSuccessorOrder.base_ordered

end VibeMath.Research.ArithmeticOrderSplit
