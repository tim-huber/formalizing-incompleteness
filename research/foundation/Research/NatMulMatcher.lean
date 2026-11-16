import Research.NatAddDefinition

/-! Native multiplication uses the same matching scheme as addition. Check
that its exported header and body coincide, then reuse the existing proofs. -/

open Lean4Lean

namespace VibeMath.Research.NatMulMatcher

open NativeDeclarationData

set_option linter.auxLemma false in
/-- Core declaration data exported from `Nat.mul.match_1`. Its header and body require separate
admission proofs. -/
def matcher : VDefVal := nativeDefinition% Nat.mul.match_1

theorem same_type : matcher.type = NatAddMatcher.matcher.type := rfl
theorem same_body : matcher.value = NatAddMatcher.matcher.value := rfl

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zero : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (cases : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)

include nat zero succ in
theorem header : matcher.toVConstant.WF env := NatAddMatcher.header nat zero succ

include nat zero succ cases in
theorem body : env.HasType matcher.uvars [] matcher.value matcher.type :=
  NatAddMatcher.body nat zero succ cases

/-- Extend `NatAddDefinition.objects` with the constant and defining equation of `matcher`. -/
def objects : List VObject := DefinitionAdmission.output NatAddDefinition.objects matcher

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatAddDefinition.objects) (.def matcher)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl rfl rfl) (body rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatAddDefinition.base_ordered

end VibeMath.Research.NatMulMatcher
