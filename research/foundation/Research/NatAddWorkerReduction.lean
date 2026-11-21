import Research.NatAddWorker
import Research.NatMatcherReduction
import Research.NatBrecOnInstances

/-! The native addition worker at zero returns its other operand. All unfolding
and matching steps are derived inside the core, including history conversions. -/

open Lean4Lean

namespace VibeMath.Research.NatAddWorkerReduction

open BetaTyping NatArithmeticHistory
open NatBelowDefinition (number)
open NatRecursorReduction (zero)
open NatAddWorker (worker matchMotive zeroBranch succBranch zeroBranchType succBranchType computationBody)

/-- Apply the native worker to its recursion index, history, and other operand. -/
def call (n h a : VExpr) : VExpr := .app (.app (.app (.const worker.name []) n) h) a
/-- Newest-first context: the other operand and the zero-index recursion history. -/
def context : List VExpr := [number, history zero]

variable {env : VEnv} (C : NatBrecOnInstances.Interface env)
    (matcherLookup : env.constants NatAddMatcher.matcher.name = some NatAddMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)

include C matcherLookup in
private theorem unfold_zero (definition : env.defeqs worker.toDefEq) :
    env.IsDefEq 0 context (call zero (.bvar 1) (.bvar 0))
      (.app (NatMatcherReduction.call one NatAddMatcher.matcher.name matchMotive (.bvar 0) zero
        zeroBranch succBranch) (.bvar 1)) number := by
  have nat := C.nat
  have zeroLookup := C.zero
  have below := C.below
  have h0 := NatAddWorker.computation_body C.nat C.zero C.succ C.recursor C.punit C.pprod C.fst
    C.below matcherLookup C.ordered C.belowEquation C.succEquation
  have h1 : env.HasType 0 [history (.bvar 0), number]
      (.lam number (computationBody NatAddMatcher.matcher.name zeroBranch succBranch)) arrow :=
    VEnv.HasType.lam (by beta_type) h0
  have h2 : env.HasType 0 [number]
      (.lam (history (.bvar 0))
        (.lam number (computationBody NatAddMatcher.matcher.name zeroBranch succBranch)))
      (.forallE (history (.bvar 0)) arrow) := VEnv.HasType.lam (by beta_type) h1
  have hz : env.HasType 0 context zero number := by beta_type
  have hh : env.HasType 0 context (.bvar 1) (history zero) := by beta_type
  have ha : env.HasType 0 context (.bvar 0) number := by beta_type
  have hδ : env.IsDefEq 0 context (.const worker.name []) worker.value worker.type :=
    .extra definition (ls := []) (by simp) rfl
  have first := apply_lambda_right hδ (h2.weakR C.ordered (by repeat constructor!) context) hz
  have h1z := VEnv.HasType.instN C.ordered (.succ .zero)
    (h1.weakR C.ordered (by repeat constructor!) context) hz
  have second := apply_lambda_right first h1z hh
  have h0z := VEnv.HasType.instN C.ordered (.succ (.succ .zero))
    (h0.weakR C.ordered (by repeat constructor!) context) hz
  have h0zh := VEnv.HasType.instN C.ordered (.succ .zero) h0z hh
  exact apply_lambda_right second h0zh ha

include C matcherLookup casesLookup in
private theorem zero_open (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.IsDefEq 0 context (call zero (.bvar 1) (.bvar 0)) (.bvar 0) number := by
  have nat := C.nat
  have zeroLookup := C.zero
  have below := C.below
  have hctx : OnCtx context (env.IsType 0) :=
    ⟨⟨trivial, _, history_type_one C.nat C.below (by beta_type)⟩, _, by beta_type⟩
  have ha : env.HasType 0 context (.bvar 0) number := by beta_type
  have hh : env.HasType 0 context (.bvar 1) (history zero) := by beta_type
  have hz : env.HasType 0 context zeroBranch zeroBranchType :=
    NatAddWorker.zero_typed C.nat C.zero C.below
  have hs := NatAddWorker.successor_typed C.nat C.zero C.succ C.recursor C.punit C.pprod C.fst C.below
    C.ordered hctx C.belowEquation C.succEquation
  have zeroTypeEq : env.IsDefEq 0 context zeroBranchType (NatMatcherReduction.zeroType matchMotive)
      (.sort (.imax one one)) :=
    VEnv.IsDefEq.forallEDF (number_type C.nat)
      (NatAddWorker.match_beta C.nat C.below (by beta_type) (by beta_type)).symm
  have succTypeEq : env.IsDefEq 0 context succBranchType (NatMatcherReduction.succType matchMotive)
      (.sort (.imax one (.imax one one))) := by
    have succ := C.succ
    exact VEnv.IsDefEq.forallEDF (number_type C.nat) (VEnv.IsDefEq.forallEDF (number_type C.nat)
      (NatAddWorker.match_beta C.nat C.below (by beta_type) (by beta_type)).symm)
  have matched := NatMatcherReduction.zero_rule C.nat C.zero C.succ C.recursor casesLookup
    C.ordered hctx NatAddMatcher.matcher.name matcherEquation casesEquation C.zeroEquation
    (by decide) (NatAddWorker.match_type C.nat C.below) ha
    (convert hz zeroTypeEq) (convert hs succTypeEq)
  have normal := convert_eq matched (NatAddWorker.match_beta C.nat C.below ha (by beta_type))
  have applied : env.IsDefEq 0 context
      (.app (NatMatcherReduction.call one NatAddMatcher.matcher.name matchMotive (.bvar 0) zero
        zeroBranch succBranch) (.bvar 1))
      (.app (.app zeroBranch (.bvar 0)) (.bvar 1)) number := VEnv.IsDefEq.appDF normal hh
  have first := apply_lambda_right hz (by beta_type) ha
  have second := apply_lambda_right first (by beta_type) hh
  exact (unfold_zero C matcherLookup definition).trans (applied.trans second)

include C matcherLookup casesLookup in
/-- The zero computation is independent of the supplied, well-typed empty history. -/
theorem zero_rule {Γ : List VExpr} {h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (hh : env.HasType 0 Γ h (history zero)) (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (call zero h a) a number := by
  have zeroLookup := C.zero
  have source := zero_open C matcherLookup casesLookup definition matcherEquation casesEquation
  let args := (VExpr.Subst.id.cons h).cons a
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args context :=
    .cons (.cons .nil (history_type_one C.nat C.below (by beta_type)) hh)
      (number_type C.nat) ha
  have out := source.subst C.ordered typed contextWF
  simpa [call, zero, number, args, VExpr.subst, VExpr.Subst.cons] using out

end VibeMath.Research.NatAddWorkerReduction
