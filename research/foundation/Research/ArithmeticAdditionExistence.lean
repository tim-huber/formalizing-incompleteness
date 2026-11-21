import Research.ArithmeticDifference

/-! The final addition witness: bounded existence of the difference, normalized
to Foundation's arithmetic syntax using the checked classical logic interface. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticAdditionExistence

open NativeDeclarationData BetaTyping

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Normalize the bounded-difference implication to the source theory's sentence. -/
theorem difference_nnf (x y : Nat) :
    (Nat.lt x y → False) ∨
      ∃ d : Nat, Nat.lt d (Nat.add y (Nat.succ Nat.zero)) ∧ Eq (Nat.add x d) y :=
  ArithmeticPositiveOne.implication_nnf (Nat.lt x y)
    (∃ d : Nat, Nat.lt d (Nat.add y (Nat.succ Nat.zero)) ∧ Eq (Nat.add x d) y)
    (ArithmeticDifference.bounded_difference x y) (Classical.em (Nat.lt x y))

/-- Exported proof data, separately checked in the modeled theory below. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionExistence.difference_nnf

theorem witness_type : witness.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addEqOfLt := rfl

/-- The existential conclusion, with the bound and equation under its new binder. -/
def condition (x y : VExpr) : VExpr :=
  .app (.app (.const ``Exists [.succ .zero]) NatOrderProofs.number)
    (.lam NatOrderProofs.number (LeanSyntax.binary ``And
      (NatOrderProofs.lt (.bvar 0)
        (NatAddReduction.addition y.lift (NatOrderProofs.successor (.const ``Nat.zero []))))
      (EqualityRules.eqApp (.succ .zero) NatOrderProofs.number
        (NatAddReduction.addition x.lift (.bvar 0)) y.lift)))

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (andLookup : env.constants ``And = some LogicalAdmission.andConstant)
    (existsLookup : env.constants ``Exists = some LogicalAdmission.existsConstant)
    (falseLookup : env.constants ``False = some LogicalAdmission.falseConstant)
    (orLookup : env.constants ``Or = some LogicalAdmission.orConstant)
    (differenceLookup : env.constants ArithmeticDifference.bounded.name =
      some ArithmeticDifference.bounded.toVConstant)
    (nnfLookup : env.constants ArithmeticPositiveOne.implication.name =
      some ArithmeticPositiveOne.implication.toVConstant)

include natLookup zeroLookup succLookup ltLookup addLookup eqLookup andLookup existsLookup
    falseLookup orLookup in
theorem header : witness.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup ltLookup addLookup eqLookup andLookup existsLookup
    differenceLookup nnfLookup in
theorem body (S : PropositionalRules.Signature env) :
    env.HasType witness.uvars [] witness.value witness.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)
  let number := NatOrderProofs.number
  let p := NatOrderProofs.lt (.bvar 1) (.bvar 0)
  let q := condition (.bvar 1) (.bvar 0)
  have hc : env.HasType 0 [number, number] (.const ArithmeticPositiveOne.implication.name [])
      (ArithmeticPositiveOne.implication.type.instL []) := by beta_type
  have hp := VEnv.HasType.app (a := p) hc (by beta_type)
  have hq := VEnv.HasType.app (a := q) hp (by beta_type)
  have hf := VEnv.HasType.app
    (a := .app (.app (.const ArithmeticDifference.bounded.name []) (.bvar 1)) (.bvar 0))
    hq (by beta_type)
  exact VEnv.HasType.app hf (S.excluded_middle (p := p) (by beta_type))

/-- Admit the normalized sentence only after checking its proof. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticDifference.objects witness

private theorem logic : PropositionalRules.Signature (FiniteCertificates.environment ArithmeticDifference.objects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticDifference.objects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (by apply header <;> rfl) (by apply body (S := logic) <;> rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticDifference.base_ordered

/-- All five addition axioms are now supplied; this is the eleventh finite-base witness. -/
theorem addEqOfLt : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addEqOfLt) := by
  refine ⟨.const witness.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const witness.name [])
      (witness.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← witness_type]
  simpa [witness, VExpr.instL, VLevel.inst] using hc

/-- Preserve the previous witnesses through the complete difference construction. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticAdditionOrder.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono (VEnv.LE.trans ArithmeticDifference.history.monotone step.monotone)⟩

end VibeMath.Research.ArithmeticAdditionExistence
