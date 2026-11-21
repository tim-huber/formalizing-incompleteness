import Research.ArithmeticIrreflexivity
import Research.NatAddReduction

/-! A seventh PA-minus witness: the zero law for actual native addition,
using the checked compiled-definition computation rather than an arithmetic axiom. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticAdditionZero

open NativeDeclarationData BetaTyping
open NatRecursorReduction (number zero)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Native addition at zero computes to its other argument. -/
theorem addition_zero (n : Nat) : Eq (Nat.add n Nat.zero) n := @Eq.refl Nat n

/-- The exported reflexivity proof still needs its computational type conversion checked. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionZero.addition_zero

theorem witness_type : witness.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addZero := rfl

variable {env : VEnv}

theorem header (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant) :
    witness.toVConstant.WF env := ⟨_, by beta_type⟩

theorem body (C : NatBrecOnInstances.Interface env)
    (matcherLookup : env.constants NatAddMatcher.matcher.name = some NatAddMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)
    (brecLookup : env.constants ``Nat.brecOn = some NatBrecOnDefinition.brecOn.toVConstant)
    (workerLookup : env.constants NatAddWorker.worker.name = some NatAddWorker.worker.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (reflLookup : env.constants ``Eq.refl = some LogicalAdmission.eqReflConstant)
    (definition : env.defeqs NatAddDefinition.addition.toDefEq)
    (workerEquation : env.defeqs NatAddWorker.worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.HasType witness.uvars [] witness.value witness.type := by
  have nat := C.nat
  refine VEnv.HasType.lam (by beta_type) ?_
  have hn : env.HasType 0 [number] (.bvar 0) number := by beta_type
  have computation := NatAddReduction.zero_rule C matcherLookup casesLookup brecLookup workerLookup
    (Γ := [number]) ⟨trivial, _, by beta_type⟩ definition workerEquation matcherEquation casesEquation hn
  have equality : env.HasType 0 [number] (.app (.const ``Eq [.succ .zero]) number)
      (.forallE number (.forallE number (.sort .zero))) := by beta_type
  exact convert (by beta_type)
    (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF equality computation.symm) hn)

/-- The previously admitted arithmetic environment retains every native computation ingredient. -/
private theorem input_computation :
    NatBrecOnInstances.Interface (FiniteCertificates.environment ArithmeticIrreflexivity.objects) where
  ordered := ArithmeticIrreflexivity.base_ordered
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

/-- Add the arithmetic theorem only after checking its body. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticIrreflexivity.objects witness

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticIrreflexivity.objects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl rfl)
    (body input_computation rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticIrreflexivity.base_ordered

/-- Native computation capabilities persist after checking the zero-law theorem. -/
theorem computation_interface : NatBrecOnInstances.Interface (FiniteCertificates.environment objects) :=
  input_computation.mono step.monotone base_ordered

/-- The seventh finite-base witness has exactly Foundation's translated arithmetic type. -/
theorem addZero : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addZero) := by
  refine ⟨.const witness.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const witness.name [])
      (witness.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← witness_type]
  simpa [witness, VExpr.instL, VLevel.inst] using hc

private theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticIrreflexivity.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono step.monotone⟩

/-- Preserve the earlier `zeroLe` witness through the checked extension. -/
theorem zeroLe : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) :=
  previous ArithmeticIrreflexivity.zeroLe

/-- Preserve the earlier `zeroLtOne` witness through the checked extension. -/
theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) :=
  previous ArithmeticIrreflexivity.zeroLtOne

/-- Preserve the earlier `ltTrans` witness through the checked extension. -/
theorem ltTrans : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTrans) :=
  previous ArithmeticIrreflexivity.ltTrans

/-- Preserve the earlier `oneLeOfZeroLt` witness through the checked extension. -/
theorem oneLeOfZeroLt : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.oneLeOfZeroLt) :=
  previous ArithmeticIrreflexivity.oneLeOfZeroLt

/-- Preserve the earlier `ltTri` witness through the checked extension. -/
theorem ltTri : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTri) :=
  previous ArithmeticIrreflexivity.ltTri

/-- Preserve the earlier `ltIrrefl` witness through the checked extension. -/
theorem ltIrrefl : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltIrrefl) :=
  previous ArithmeticIrreflexivity.ltIrrefl

end VibeMath.Research.ArithmeticAdditionZero
