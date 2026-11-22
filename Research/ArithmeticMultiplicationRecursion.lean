import Research.ArithmeticAdditionExistence
import Research.NatMulReduction

/-! Checked equality proofs for native multiplication's computation equations.
The zero equation supplies another PA-minus witness; the successor equation is
reusable by the remaining multiplication induction proofs. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticMultiplicationRecursion

open NativeDeclarationData BetaTyping
open NatRecursorReduction (number zero)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Native multiplication by zero computes to zero. -/
theorem multiplication_zero (a : Nat) : Eq (Nat.mul a Nat.zero) Nat.zero := @Eq.refl Nat Nat.zero

/-- The next multiplication result adds one more copy of the first factor. -/
theorem multiplication_successor (a n : Nat) :
    Eq (Nat.mul a (Nat.succ n)) (Nat.add (Nat.mul a n) a) := @Eq.refl Nat (Nat.add (Nat.mul a n) a)

/-- Exported zero computation proof, independently checked below. -/
def zeroProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationRecursion.multiplication_zero
/-- Exported successor computation proof. -/
def successorProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationRecursion.multiplication_successor

theorem zero_type : zeroProof.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulZero := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (mulLookup : env.constants ``Nat.mul = some NatMulDefinition.multiplication.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (reflLookup : env.constants ``Eq.refl = some LogicalAdmission.eqReflConstant)
    (matcherLookup : env.constants NatMulMatcher.matcher.name = some NatMulMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)
    (brecLookup : env.constants ``Nat.brecOn = some NatBrecOnDefinition.brecOn.toVConstant)
    (workerLookup : env.constants NatMulWorker.worker.name = some NatMulWorker.worker.toVConstant)

include natLookup zeroLookup mulLookup eqLookup in
theorem zero_header : zeroProof.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup succLookup mulLookup addLookup eqLookup in
theorem successor_header : successorProof.toVConstant.WF env := ⟨_, by beta_type⟩

include addLookup eqLookup reflLookup matcherLookup casesLookup brecLookup workerLookup in
theorem zero_body (C : NatBrecOnInstances.Interface env)
    (definition : env.defeqs NatMulDefinition.multiplication.toDefEq)
    (workerEquation : env.defeqs NatMulWorker.worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatMulMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.HasType zeroProof.uvars [] zeroProof.value zeroProof.type := by
  have nat := C.nat
  have zeroLookup := C.zero
  refine VEnv.HasType.lam (by beta_type) ?_
  have ha : env.HasType 0 [number] (.bvar 0) number := by beta_type
  have computation := NatMulReduction.zero_rule C matcherLookup casesLookup brecLookup workerLookup addLookup
    (Γ := [number]) ⟨trivial, _, by beta_type⟩ definition workerEquation matcherEquation casesEquation ha
  have equality : env.HasType 0 [number] (.app (.const ``Eq [.succ .zero]) number)
      (.forallE number (.forallE number (.sort .zero))) := by beta_type
  exact convert (by beta_type)
    (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF equality computation.symm) computation.hasType.2)

include mulLookup addLookup eqLookup reflLookup matcherLookup casesLookup brecLookup workerLookup in
theorem successor_body (C : NatBrecOnInstances.Interface env)
    (definition : env.defeqs NatMulDefinition.multiplication.toDefEq)
    (workerEquation : env.defeqs NatMulWorker.worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatMulMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.HasType successorProof.uvars [] successorProof.value successorProof.type := by
  have nat := C.nat
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)
  have ha : env.HasType 0 [number, number] (.bvar 1) number := by beta_type
  have hn : env.HasType 0 [number, number] (.bvar 0) number := by beta_type
  have computation := NatMulReduction.succ_rule C matcherLookup casesLookup brecLookup workerLookup addLookup
    (Γ := [number, number]) ⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩
    definition workerEquation matcherEquation casesEquation ha hn
  have equality : env.HasType 0 [number, number] (.app (.const ``Eq [.succ .zero]) number)
      (.forallE number (.forallE number (.sort .zero))) := by beta_type
  exact convert (by beta_type)
    (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF equality computation.symm) computation.hasType.2)

private theorem input_computation :
    NatBrecOnInstances.Interface (FiniteCertificates.environment ArithmeticAdditionExistence.objects) where
  ordered := ArithmeticAdditionExistence.base_ordered
  nat := rfl
  zero := rfl
  succ := rfl
  recursor := rfl
  punit := rfl
  unit := rfl
  pprod := rfl
  pair := rfl
  below := rfl
  go := rfl
  fst := rfl
  prodRec := rfl
  cases := rfl
  brecEquation := by decide
  goEquation := by decide
  belowEquation := by decide
  zeroEquation := by decide
  succEquation := by decide
  fstEquation := by decide
  casesEquation := by decide
  prodEquation := by decide

/-- Admit the checked multiplication-zero theorem. -/
def zeroObjects : List VObject := OpaqueAdmission.output ArithmeticAdditionExistence.objects zeroProof
/-- Admit the checked successor theorem for later induction proofs. -/
def objects : List VObject := OpaqueAdmission.output zeroObjects successorProof

theorem zero_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticAdditionExistence.objects)
    (.opaque zeroProof) (FiniteCertificates.environment zeroObjects) :=
  OpaqueAdmission.step _ _ (by apply zero_header <;> rfl)
    (by apply zero_body (C := input_computation) <;> first | rfl | decide) rfl

theorem successor_step : SafeAdmission.Step (FiniteCertificates.environment zeroObjects)
    (.opaque successorProof) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (by apply successor_header <;> rfl)
    (by
      apply successor_body (C := input_computation.mono zero_step.monotone
        (zero_step.ordered ArithmeticAdditionExistence.base_ordered)) <;> first | rfl | decide) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticAdditionExistence.objects)
    [.opaque zeroProof, .opaque successorProof] (FiniteCertificates.environment objects) :=
  .cons zero_step (.cons successor_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticAdditionExistence.base_ordered

/-- The twelfth arithmetic witness has exactly Foundation's translated type. -/
theorem mulZero : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulZero) := by
  refine ⟨.const zeroProof.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const zeroProof.name [])
      (zeroProof.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← zero_type]
  simpa [zeroProof, VExpr.instL, VLevel.inst] using hc

/-- All previous arithmetic witnesses persist after checked multiplication admission. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticAdditionExistence.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono history.monotone⟩

end VibeMath.Research.ArithmeticMultiplicationRecursion
