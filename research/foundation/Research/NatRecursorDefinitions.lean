import Research.NatAdmission
import Research.NativeDeclarationData
import Research.DefinitionAdmission

/-!
Admission of the actual native recursor wrappers used by compiled Nat
functions. Their bodies are exported as data and checked independently using
only the formal Nat package's four constant lookups.
-/

open Lean4Lean

namespace VibeMath.Research.NatRecursorDefinitions

open NativeDeclarationData NatAdmission FiniteCertificates

/-- Core declaration data exported from `Nat.recOn`. Its header and body require separate admission
proofs. -/
def recOn : VDefVal := nativeDefinition% Nat.recOn
/-- Core declaration data exported from `Nat.casesOn`. Its header and body require separate
admission proofs. -/
def casesOn : VDefVal := nativeDefinition% Nat.casesOn

variable {env : VEnv}
    (nat : env.constants ``Nat = some natConstant)
    (zero : env.constants ``Nat.zero = some zeroConstant)
    (succ : env.constants ``Nat.succ = some succConstant)
    (recursor : env.constants ``Nat.rec = some recConstant)

include nat zero succ in
theorem recOn_header : recOn.toVConstant.WF env := ⟨_, by type_tac⟩

include nat zero succ recursor in
theorem recOn_body : env.HasType recOn.uvars [] recOn.value recOn.type := by type_tac

include nat zero succ in
theorem casesOn_header : casesOn.toVConstant.WF env := ⟨_, by type_tac⟩

include nat zero succ recursor in
theorem casesOn_body : env.HasType casesOn.uvars [] casesOn.value casesOn.type := by type_tac

/-- Extend `NatAdmission.objects` with the constant and defining equation of `recOn`. -/
def recOnObjects : List VObject := DefinitionAdmission.output NatAdmission.objects recOn

/-- Extend `recOnObjects` with the constant and defining equation of `casesOn`. -/
def objects : List VObject := DefinitionAdmission.output recOnObjects casesOn

theorem recOn_step : SafeAdmission.Step (environment NatAdmission.objects) (.def recOn)
    (environment recOnObjects) :=
  DefinitionAdmission.step _ _ (recOn_header rfl rfl rfl) (recOn_body rfl rfl rfl rfl) rfl

theorem casesOn_step : SafeAdmission.Step (environment recOnObjects) (.def casesOn)
    (environment objects) :=
  DefinitionAdmission.step _ _ (casesOn_header rfl rfl rfl) (casesOn_body rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (environment NatAdmission.objects) [.def recOn, .def casesOn]
    (environment objects) := .cons recOn_step (.cons casesOn_step .nil)

theorem base_ordered : (environment objects).Ordered := history.ordered NatAdmission.base_ordered

end VibeMath.Research.NatRecursorDefinitions
