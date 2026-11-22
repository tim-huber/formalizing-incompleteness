import Research.ArithmeticAdditionZero

/-! A checked object equality for native addition's successor equation. Later
arithmetic induction proofs can use this opaque theorem without replaying the
compiled recursor and matcher reductions. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticAdditionRecursion

open NativeDeclarationData BetaTyping
open NatRecursorReduction (number)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Native addition at a successor increments the preceding result. -/
theorem addition_successor (a n : Nat) :
    Eq (Nat.add a (Nat.succ n)) (Nat.succ (Nat.add a n)) :=
  @Eq.refl Nat (Nat.succ (Nat.add a n))

/-- The exported reflexivity proof requires the checked successor computation conversion. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionRecursion.addition_successor

variable {env : VEnv}

theorem header (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant) :
    witness.toVConstant.WF env := ⟨_, by beta_type⟩

theorem body (C : NatBrecOnInstances.Interface env)
    (matcherLookup : env.constants NatAddMatcher.matcher.name = some NatAddMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)
    (brecLookup : env.constants ``Nat.brecOn = some NatBrecOnDefinition.brecOn.toVConstant)
    (workerLookup : env.constants NatAddWorker.worker.name = some NatAddWorker.worker.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (reflLookup : env.constants ``Eq.refl = some LogicalAdmission.eqReflConstant)
    (definition : env.defeqs NatAddDefinition.addition.toDefEq)
    (workerEquation : env.defeqs NatAddWorker.worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.HasType witness.uvars [] witness.value witness.type := by
  have nat := C.nat
  have succ := C.succ
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)
  have ha : env.HasType 0 [number, number] (.bvar 1) number := by beta_type
  have hn : env.HasType 0 [number, number] (.bvar 0) number := by beta_type
  have computation := NatAddReduction.succ_rule C matcherLookup casesLookup brecLookup workerLookup
    (Γ := [number, number]) ⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩
    definition workerEquation matcherEquation casesEquation ha hn
  have equality : env.HasType 0 [number, number] (.app (.const ``Eq [.succ .zero]) number)
      (.forallE number (.forallE number (.sort .zero))) := by beta_type
  exact convert (by beta_type)
    (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF equality computation.symm) computation.hasType.2)

/-- Admit the successor equality after checking its proof body. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticAdditionZero.objects witness

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticAdditionZero.objects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl rfl)
    (body ArithmeticAdditionZero.computation_interface rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticAdditionZero.objects)
    [.opaque witness] (FiniteCertificates.environment objects) := .cons step .nil

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticAdditionZero.base_ordered

/-- Keep the checked computation interface available for later arithmetic declarations. -/
theorem computation_interface : NatBrecOnInstances.Interface (FiniteCertificates.environment objects) :=
  ArithmeticAdditionZero.computation_interface.mono step.monotone base_ordered

end VibeMath.Research.ArithmeticAdditionRecursion
