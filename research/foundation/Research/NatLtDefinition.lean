import Research.NatLeAdmission

/-! Check and admit native Nat.lt over the concrete natural-number order package. -/

open Lean4Lean

namespace VibeMath.Research.NatLtDefinition

open NativeDeclarationData

/-- Core declaration data exported from `Nat.lt`. Its header and body require separate admission
proofs. -/
def lessThan : VDefVal := nativeDefinition% Nat.lt

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (le : env.constants ``Nat.le = some NatLeAdmission.leConstant)

include nat in
theorem header : lessThan.toVConstant.WF env := ⟨_, by type_tac⟩

include nat succ le in
theorem body : env.HasType lessThan.uvars [] lessThan.value lessThan.type := by type_tac

/-- Extend `NatLeAdmission.objects` with the constant and defining equation of `lessThan`. -/
def objects : List VObject := DefinitionAdmission.output NatLeAdmission.objects lessThan

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatLeAdmission.objects) (.def lessThan)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl) (body rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatLeAdmission.base_ordered

theorem multiplication_lookup : (FiniteCertificates.environment objects).constants ``Nat.mul =
    some ⟨0, LeanTyping.binaryNat⟩ := rfl

theorem addition_lookup : (FiniteCertificates.environment objects).constants ``Nat.add =
    some ⟨0, LeanTyping.binaryNat⟩ := rfl

theorem lessThan_lookup : (FiniteCertificates.environment objects).constants ``Nat.lt =
    some ⟨0, LeanTyping.binaryRelation⟩ := rfl

end VibeMath.Research.NatLtDefinition
