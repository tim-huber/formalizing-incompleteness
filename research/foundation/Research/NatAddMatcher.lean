import Research.NatBrecOnDefinition

/-! Check and admit the actual match helper used by native Nat.add. -/

open Lean4Lean

namespace VibeMath.Research.NatAddMatcher

open NativeDeclarationData BetaTyping
open NatBelowDefinition (number)

-- This exact compiled helper is part of the pinned native implementation.
set_option linter.auxLemma false in
def matcher : VDefVal := nativeDefinition% Nat.add.match_1

def motiveType : VExpr := .forallE number (.forallE number (.sort (.param 0)))
def zeroBranchType : VExpr := .forallE number
  (.app (.app (.bvar 3) (.bvar 0)) (.const ``Nat.zero []))
def succBranchType : VExpr := .forallE number (.forallE number
  (.app (.app (.bvar 5) (.bvar 1)) (.app (.const ``Nat.succ []) (.bvar 0))))
def context : List VExpr := [succBranchType, zeroBranchType, number, number, motiveType]
def caseMotive : VExpr := .lam number (.app (.app (.bvar 5) (.bvar 4)) (.bvar 0))
def branch : VExpr := .lam number (.app (.app (.bvar 1) (.bvar 4)) (.bvar 0))

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zero : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (cases : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)

include nat zero succ in
theorem header : matcher.toVConstant.WF env := ⟨_, by type_tac⟩

include nat zero succ cases in
theorem body : env.HasType matcher.uvars [] matcher.value matcher.type := by
  have hc : env.HasType 1 context (.const ``Nat.casesOn [.param 0])
      (NatRecursorDefinitions.casesOn.type.instL [.param 0]) :=
    VEnv.HasType.const cases (by decide) rfl
  have hm := VEnv.HasType.app (a := caseMotive) hc (by type_tac)
  have hn := VEnv.HasType.app (a := .bvar 2) hm (by type_tac)
  have hz : env.HasType 1 context (.app (.bvar 1) (.bvar 3))
      (.app caseMotive (.const ``Nat.zero [])) :=
    type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have hs : env.HasType 1 context branch
      (.forallE number (.app caseMotive.lift (.app (.const ``Nat.succ []) (.bvar 0)))) := by
    refine VEnv.HasType.lam (by type_tac) ?_
    exact type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have happ := VEnv.HasType.app (VEnv.HasType.app hn hz) hs
  have hβ : env.IsDefEq 1 context (.app caseMotive (.bvar 2))
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)) (.sort (.param 0)) := by
    refine VEnv.IsDefEq.beta (B := .sort (.param 0)) ?_ ?_ <;> type_tac
  have hfinal := BetaTyping.convert happ hβ
  exact VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) hfinal))))

def objects : List VObject := DefinitionAdmission.output NatBrecOnDefinition.objects matcher

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatBrecOnDefinition.objects) (.def matcher)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl rfl rfl) (body rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatBrecOnDefinition.base_ordered

end VibeMath.Research.NatAddMatcher
