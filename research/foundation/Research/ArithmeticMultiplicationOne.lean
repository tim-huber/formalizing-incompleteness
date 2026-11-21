import Research.ArithmeticMultiplicationRecursion

/-! Multiplication by one follows from checked multiplication computation and
the previously proved addition laws. No new reduction rule or axiom is needed. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticMultiplicationOne

open NativeDeclarationData BetaTyping
open EqualityCombinators (transitivity)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Expand the successor of zero, commute the resulting sum, and use the zero laws. -/
theorem multiplication_one (a : Nat) : Eq (Nat.mul a (Nat.succ Nat.zero)) a :=
  @transitivity Nat (Nat.mul a (Nat.succ Nat.zero)) (Nat.add (Nat.mul a Nat.zero) a) a
    (ArithmeticMultiplicationRecursion.multiplication_successor a Nat.zero)
    (@transitivity Nat (Nat.add (Nat.mul a Nat.zero) a) (Nat.add a (Nat.mul a Nat.zero)) a
      (ArithmeticAdditionLaws.commutativity (Nat.mul a Nat.zero) a)
      (@transitivity Nat (Nat.add a (Nat.mul a Nat.zero)) (Nat.add a Nat.zero) a
        (@congrArg Nat Nat (Nat.mul a Nat.zero) Nat.zero (Nat.add a)
          (ArithmeticMultiplicationRecursion.multiplication_zero a))
        (ArithmeticAdditionZero.addition_zero a)))

/-- Exported multiplication-one proof, independently checked below. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationOne.multiplication_one

theorem witness_type : witness.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulOne := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (mulLookup : env.constants ``Nat.mul = some NatMulDefinition.multiplication.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)
    (transLookup : env.constants EqualityCombinators.transitivityProof.name =
      some EqualityCombinators.transitivityProof.toVConstant)
    (commLookup : env.constants ArithmeticAdditionLaws.commutative.name =
      some ArithmeticAdditionLaws.commutative.toVConstant)
    (addZeroLookup : env.constants ArithmeticAdditionZero.witness.name =
      some ArithmeticAdditionZero.witness.toVConstant)
    (mulZeroLookup : env.constants ArithmeticMultiplicationRecursion.zeroProof.name =
      some ArithmeticMultiplicationRecursion.zeroProof.toVConstant)
    (mulSuccLookup : env.constants ArithmeticMultiplicationRecursion.successorProof.name =
      some ArithmeticMultiplicationRecursion.successorProof.toVConstant)

include natLookup zeroLookup succLookup mulLookup eqLookup in
theorem header : witness.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup mulLookup addLookup congrLookup transLookup
    commLookup addZeroLookup mulZeroLookup mulSuccLookup in
theorem body : env.HasType witness.uvars [] witness.value witness.type := by beta_type

/-- Admit multiplication by one after checking its complete proof. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticMultiplicationRecursion.objects witness

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticMultiplicationRecursion.objects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (by apply header <;> rfl) (by apply body <;> rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticMultiplicationRecursion.base_ordered

/-- The thirteenth arithmetic witness has the exact translated multiplication-one type. -/
theorem mulOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulOne) := by
  refine ⟨.const witness.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const witness.name [])
      (witness.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← witness_type]
  simpa [witness, VExpr.instL, VLevel.inst] using hc

/-- Preserve all earlier witnesses through the checked extension. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticMultiplicationRecursion.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono step.monotone⟩

end VibeMath.Research.ArithmeticMultiplicationOne
