import Research.NatMulWorker

/-! Check and admit native multiplication using its checked compiled worker. -/

open Lean4Lean

namespace VibeMath.Research.NatMulDefinition

open NativeDeclarationData

/-- Core declaration data exported from `Nat.mul`. Its header and body require separate admission
proofs. -/
def multiplication : VDefVal := nativeDefinition% Nat.mul

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (belowLookup : env.constants ``Nat.below = some NatBelowDefinition.below.toVConstant)
    (brecLookup : env.constants ``Nat.brecOn = some NatBrecOnDefinition.brecOn.toVConstant)
    (workerLookup : env.constants ``Nat.mul._f = some NatMulWorker.worker.toVConstant)

include nat in
theorem header : multiplication.toVConstant.WF env := NatAddDefinition.header nat

include nat belowLookup brecLookup workerLookup in
theorem body : env.HasType multiplication.uvars [] multiplication.value multiplication.type :=
  NatAddDefinition.wrapper_typed nat belowLookup brecLookup ``Nat.mul._f workerLookup

/-- Extend `NatMulWorker.objects` with the constant and defining equation of `multiplication`. -/
def objects : List VObject := DefinitionAdmission.output NatMulWorker.objects multiplication

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatMulWorker.objects) (.def multiplication)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl) (body rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment NatAddDefinition.objects)
    [.def NatMulMatcher.matcher, .def NatMulWorker.worker, .def multiplication]
    (FiniteCertificates.environment objects) :=
  .cons NatMulMatcher.step (.cons NatMulWorker.step (.cons step .nil))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatMulWorker.base_ordered

theorem multiplication_lookup : (FiniteCertificates.environment objects).constants ``Nat.mul =
    some ⟨0, LeanTyping.binaryNat⟩ := rfl

theorem addition_lookup : (FiniteCertificates.environment objects).constants ``Nat.add =
    some ⟨0, LeanTyping.binaryNat⟩ := rfl

end VibeMath.Research.NatMulDefinition
