import Research.BetaTyping
import Research.ProductAdmission

/-!
Check the actual native Nat.below body, including its beta and universe
conversions, then admit it over the concrete Nat/PUnit/PProd core environment.
-/

open Lean4Lean

namespace VibeMath.Research.NatBelowDefinition

open NativeDeclarationData NatAdmission BetaTyping

/-- Core declaration data exported from `Nat.below`. Its header and body require separate admission
proofs. -/
def below : VDefVal := nativeDefinition% Nat.below

/-- Reuse the admitted unit-type header as the base of the recursion-history construction. -/
abbrev punitConstant := ProductAdmission.punitConstant
/-- Reuse the admitted product-type header to extend a recursion history by one result. -/
abbrev pprodConstant := ProductAdmission.pprodConstant

/-- The universe `max 1 u` of histories for a motive in universe `u`. -/
def level : VLevel := .max (.succ .zero) (.param 0)
/-- The core constant `Nat` with no universe arguments. -/
def number : VExpr := .const ``Nat []
/-- The constant universe-valued motive for constructing history types by primitive recursion. -/
def motive : VExpr := .lam number (.sort level)
/-- The unreduced dependent step type of the history-type recursor. -/
def rawStep : VExpr := .forallE number
  (.forallE (.app motive (.bvar 0)) (.app motive (.app (.const ``Nat.succ []) (.bvar 1))))
/-- The reduced step type: an index and a history type produce the next history type. -/
def normalStep : VExpr := .forallE number (.forallE (.sort level) (.sort level))
/-- Extend a history type by pairing the motive's result at the predecessor with that history. -/
def stepValue : VExpr := .lam number (.lam (.sort level)
  (.app (.app (.const ``PProd [.param 0, level]) (.app (.bvar 3) (.bvar 1))) (.bvar 0)))
/-- Newest-first context containing the recursion index and the original motive. -/
def context : List VExpr := [number, .forallE number (.sort (.param 0))]

variable {env : VEnv}
    (nat : env.constants ``Nat = some natConstant)
    (zero : env.constants ``Nat.zero = some zeroConstant)
    (succ : env.constants ``Nat.succ = some succConstant)
    (recursor : env.constants ``Nat.rec = some recConstant)
    (punit : env.constants ``PUnit = some punitConstant)
    (pprod : env.constants ``PProd = some pprodConstant)

private theorem motive_beta {Γ : List VExpr} {n : VExpr} (hn : env.HasType 1 Γ n number) :
    env.IsDefEq 1 Γ (.app motive n) (.sort level) (.sort (.succ level)) :=
  .beta (VEnv.HasType.sort (by decide)) hn

include nat in
theorem header : below.toVConstant.WF env := ⟨_, by type_tac⟩

include nat pprod in
private theorem step_typed : env.HasType 1 context stepValue normalStep := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
  refine VEnv.IsDefEq.defeqDF (A := .sort (.max (.max (.succ .zero) (.param 0)) level))
    (u := .succ (.max (.max (.succ .zero) (.param 0)) level)) ?_ ?_
  · exact .sortDF (by decide) (by decide) (by unfold level; core_level)
  · type_tac

include nat succ in
private theorem step_types : env.IsDefEq 1 context normalStep rawStep
    (.sort (.imax (.succ .zero) (.imax (.succ level) (.succ level)))) := by
  refine VEnv.IsDefEq.forallEDF (by type_tac) ?_
  refine VEnv.IsDefEq.forallEDF (motive_beta (by type_tac)).symm ?_
  exact (motive_beta (by type_tac)).symm

include nat succ pprod in
theorem step_body : env.HasType 1 context stepValue rawStep :=
  .defeqDF (step_types nat succ) (step_typed nat pprod)

/-- The primitive recursor building history types from a unit base and product extension. -/
def recursionValue : VExpr :=
  .app (.app (.app (.app (.const ``Nat.rec [.succ level]) motive) (.const ``PUnit [level]))
    stepValue) (.bvar 0)

/-- Abstract the recursion index from the history-type construction. -/
def innerValue : VExpr := .lam number recursionValue

include nat zero succ recursor punit pprod in
theorem recursion_body : env.HasType 1 context recursionValue (.sort level) := by
  have hrec : env.HasType 1 context (.app (.const ``Nat.rec [.succ level]) motive)
      (.forallE (.app motive (.const ``Nat.zero []))
        (.forallE rawStep (.forallE number (.app motive (.bvar 0))))) := by type_tac
  have hz : env.HasType 1 context (.const ``PUnit [level]) (.app motive (.const ``Nat.zero [])) :=
    .defeqDF (motive_beta (by type_tac)).symm (by type_tac)
  have hs : env.HasType 1 context stepValue rawStep :=
    step_body nat succ pprod
  have hn : env.HasType 1 context (.bvar 0) number := by type_tac
  have hbody := VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app hrec hz) hs) hn
  exact VEnv.IsDefEq.defeqDF (motive_beta hn) hbody

include nat zero succ recursor punit pprod in
theorem inner_body : env.HasType 1 [.forallE number (.sort (.param 0))]
    innerValue (.forallE number (.sort level)) :=
  VEnv.HasType.lam (by type_tac) (recursion_body nat zero succ recursor punit pprod)

include nat zero succ recursor punit pprod in
theorem body : env.HasType below.uvars [] below.value below.type :=
  VEnv.HasType.lam (by type_tac) (inner_body nat zero succ recursor punit pprod)

/-- Extend `ProductAdmission.objects` with the constant and defining equation of `below`. -/
def objects : List VObject := DefinitionAdmission.output ProductAdmission.objects below

theorem step : SafeAdmission.Step (FiniteCertificates.environment ProductAdmission.objects) (.def below)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl) (body rfl rfl rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ProductAdmission.base_ordered

end VibeMath.Research.NatBelowDefinition
