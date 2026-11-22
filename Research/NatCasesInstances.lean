import Research.NatCasesReduction

/-! Instantiate the proved native case-analysis equations at arbitrary universe
levels, including the closed universe used by arithmetic workers. -/

open Lean4Lean

namespace VibeMath.Research.NatCasesInstances

open BetaTyping
open NatCasesReduction (context arguments succType)
open NatRecursorReduction (number zero successor motiveType)

/-- Apply native case analysis at an explicit universe level. -/
def casesCall (u : VLevel) (m n z s : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Nat.casesOn [u]) m) n) z) s

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)

include nat zeroLookup succLookup in
private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u : VLevel} {m n z s : VExpr}
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) (hz : env.HasType U Γ z (.app m zero))
    (hs : env.HasType U Γ s (succType m)) :
    VEnv.Ctx.SubstEq env U Γ (arguments m n z s) (arguments m n z s)
      (context.map (VExpr.instL [u])) := by
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have hM : env.HasType 1 [] motiveType (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    by beta_type
  have hZ : env.HasType 1 [number, motiveType] (.app (.bvar 1) zero) (.sort (.param 0)) :=
    by beta_type
  have hS : env.HasType 1 [.app (.bvar 1) zero, number, motiveType] (succType (.bvar 2))
      (.sort (.imax (.succ .zero) (.param 0))) := by beta_type
  refine .cons (.cons (.cons (.cons .nil (hM.instL levels) hm) (VEnv.HasType.const nat (by simp) rfl) hn)
    (hZ.instL levels) hz) (hS.instL levels) ?_
  simpa [VEnv.HasType, succType, successor, number, arguments, VExpr.instL, VLevel.inst,
    VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift',
    VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN] using hs

include nat zeroLookup succLookup in
private theorem context_wf : OnCtx context (env.IsType 1) :=
  ⟨⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩

include nat zeroLookup succLookup recLookup in
/-- At any result universe, case analysis at zero selects its zero case. -/
theorem zero_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m z s : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hz : env.HasType U Γ z (.app m zero)) (hs : env.HasType U Γ s (succType m)) :
    env.IsDefEq U Γ (casesCall u m zero z s) z (.app m zero) := by
  have source := NatCasesReduction.zero_rule nat zeroLookup succLookup recLookup ordered
    (context_wf nat zeroLookup succLookup) equation recEquation
    (show env.HasType 1 context (.bvar 3) motiveType by beta_type)
    (show env.HasType 1 context (.bvar 1) (.app (.bvar 3) zero) by beta_type)
    (show env.HasType 1 context (.bvar 0) (succType (.bvar 3)) by beta_type)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args := arguments_typed nat zeroLookup succLookup hu hm
    (show env.HasType U Γ zero number from VEnv.HasType.const zeroLookup (by simp) rfl) hz hs
  have out := (source.instL levels).subst ordered args contextWF
  simpa [casesCall, NatCasesReduction.casesCall, zero, arguments, VExpr.instL, VLevel.inst,
    VExpr.subst, VExpr.Subst.cons] using out

include nat zeroLookup succLookup recLookup in
/-- At any result universe, successor case analysis passes only the predecessor. -/
theorem succ_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m n z s : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) (hz : env.HasType U Γ z (.app m zero))
    (hs : env.HasType U Γ s (succType m)) :
    env.IsDefEq U Γ (casesCall u m (successor n) z s) (.app s n) (.app m (successor n)) := by
  have source := NatCasesReduction.succ_rule nat zeroLookup succLookup recLookup ordered
    (context_wf nat zeroLookup succLookup) equation recEquation
    (show env.HasType 1 context (.bvar 3) motiveType by beta_type)
    (show env.HasType 1 context (.bvar 2) number by beta_type)
    (show env.HasType 1 context (.bvar 1) (.app (.bvar 3) zero) by beta_type)
    (show env.HasType 1 context (.bvar 0) (succType (.bvar 3)) by beta_type)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args := arguments_typed nat zeroLookup succLookup hu hm hn hz hs
  have out := (source.instL levels).subst ordered args contextWF
  simpa [casesCall, NatCasesReduction.casesCall, successor, arguments, VExpr.instL, VLevel.inst,
    VExpr.subst, VExpr.Subst.cons] using out

end VibeMath.Research.NatCasesInstances
