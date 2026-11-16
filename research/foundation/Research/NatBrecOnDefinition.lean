import Research.NatBrecOnGo

/-! Admit native Nat.brecOn using the checked named product projection and
Nat.brecOn.go helper. -/

open Lean4Lean

namespace VibeMath.Research.NatBrecOnDefinition

open NativeDeclarationData NatBrecOnGo
open NatBelowDefinition (number level below)
open NatBelowReduction (motiveType application)

/-- Core declaration data exported from `Nat.brecOn`. Its header and body require separate admission
proofs. -/
def brecOn : VDefVal := nativeDefinition% Nat.brecOn

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (fstLookup : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant)
    (belowLookup : env.constants ``Nat.below = some below.toVConstant)
    (goLookup : env.constants ``Nat.brecOn.go = some go.toVConstant)

include nat belowLookup in
theorem header : brecOn.toVConstant.WF env := ⟨_, by type_tac⟩

include nat belowLookup goLookup fstLookup in
theorem body : env.HasType brecOn.uvars [] brecOn.value brecOn.type := by type_tac

/-- Extend `NatBrecOnGo.objects` with the constant and defining equation of `brecOn`. -/
def objects : List VObject := DefinitionAdmission.output NatBrecOnGo.objects brecOn

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatBrecOnGo.objects) (.def brecOn)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl rfl) (body rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ProductDefinitions.objects)
    [.def go, .def brecOn] (FiniteCertificates.environment objects) :=
  .cons NatBrecOnGo.step (.cons step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatBrecOnGo.base_ordered

end VibeMath.Research.NatBrecOnDefinition
