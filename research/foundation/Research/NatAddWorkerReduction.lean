import Research.NatAddWorker
import Research.NatMatcherReduction
import Research.NatBrecOnInstances

/-! The native addition worker returns its other operand at zero and increments
the previous result at a successor. All unfolding and matching steps are derived
inside the core, including history conversions. -/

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
private theorem unfold_open (definition : env.defeqs worker.toDefEq) :
    env.IsDefEq 0 NatAddWorker.context (call (.bvar 2) (.bvar 1) (.bvar 0))
      (.app (NatMatcherReduction.call one NatAddMatcher.matcher.name matchMotive (.bvar 0) (.bvar 2)
        zeroBranch succBranch) (.bvar 1)) number := by
  have nat := C.nat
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
  have hn : env.HasType 0 NatAddWorker.context (.bvar 2) number := by beta_type
  have hh : env.HasType 0 NatAddWorker.context (.bvar 1) (history (.bvar 2)) := by beta_type
  have ha : env.HasType 0 NatAddWorker.context (.bvar 0) number := by beta_type
  have hδ : env.IsDefEq 0 NatAddWorker.context (.const worker.name []) worker.value worker.type :=
    .extra definition (ls := []) (by simp) rfl
  have first := apply_lambda_right hδ (h2.weakR C.ordered (by repeat constructor!) NatAddWorker.context) hn
  have h1n := VEnv.HasType.instN C.ordered (.succ .zero)
    (h1.weakR C.ordered (by repeat constructor!) NatAddWorker.context) hn
  have second := apply_lambda_right first h1n hh
  have h0n := VEnv.HasType.instN C.ordered (.succ (.succ .zero))
    (h0.weakR C.ordered (by repeat constructor!) NatAddWorker.context) hn
  have h0nh := VEnv.HasType.instN C.ordered (.succ .zero) h0n hh
  exact apply_lambda_right second h0nh ha

include C matcherLookup in
/-- Unfold the worker at any typed index, history, and operand. -/
theorem unfold_rule {Γ : List VExpr} {n h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs worker.toDefEq)
    (hn : env.HasType 0 Γ n number) (hh : env.HasType 0 Γ h (history n))
    (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (call n h a)
      (.app (NatMatcherReduction.call one NatAddMatcher.matcher.name matchMotive a n
        zeroBranch succBranch) h) number := by
  have source := unfold_open C matcherLookup definition
  let args := ((VExpr.Subst.id.cons n).cons h).cons a
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args NatAddWorker.context :=
    .cons (.cons (.cons .nil (number_type C.nat) hn)
      (history_type_one C.nat C.below (by beta_type)) hh) (number_type C.nat) ha
  have out := source.subst C.ordered typed contextWF
  have fixed (e : VExpr) (closed : e.Closed) : e.subst args = e :=
    closed.subst_eq (by intro i hi; omega)
  simpa only [call, NatMatcherReduction.call, VExpr.subst, VExpr.Subst.cons,
    fixed matchMotive (by repeat constructor!), fixed zeroBranch (by repeat constructor!),
    fixed succBranch (by repeat constructor!),
    number, args] using out

include C in
private theorem cases_typed {Γ : List VExpr} (hctx : OnCtx Γ (env.IsType 0)) :
    env.HasType 0 Γ zeroBranch (NatMatcherReduction.zeroType matchMotive) ∧
    env.HasType 0 Γ succBranch (NatMatcherReduction.succType matchMotive) := by
  have nat := C.nat
  have zeroLookup := C.zero
  have below := C.below
  have hz : env.HasType 0 Γ zeroBranch zeroBranchType :=
    NatAddWorker.zero_typed C.nat C.zero C.below
  have hs := NatAddWorker.successor_typed C.nat C.zero C.succ C.recursor C.punit C.pprod C.fst C.below
    C.ordered hctx C.belowEquation C.succEquation
  have zeroTypeEq : env.IsDefEq 0 Γ zeroBranchType (NatMatcherReduction.zeroType matchMotive)
      (.sort (.imax one one)) :=
    VEnv.IsDefEq.forallEDF (number_type C.nat)
      (NatAddWorker.match_beta C.nat C.below (by beta_type) (by beta_type)).symm
  have succTypeEq : env.IsDefEq 0 Γ succBranchType (NatMatcherReduction.succType matchMotive)
      (.sort (.imax one (.imax one one))) := by
    have succ := C.succ
    exact VEnv.IsDefEq.forallEDF (number_type C.nat) (VEnv.IsDefEq.forallEDF (number_type C.nat)
      (NatAddWorker.match_beta C.nat C.below (by beta_type) (by beta_type)).symm)
  exact ⟨convert hz zeroTypeEq, convert hs succTypeEq⟩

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
  obtain ⟨zeroTyped, succTyped⟩ := cases_typed C hctx
  have matched := NatMatcherReduction.zero_rule C.nat C.zero C.succ C.recursor casesLookup
    C.ordered hctx NatAddMatcher.matcher.name matcherEquation casesEquation C.zeroEquation
    (by decide) (NatAddWorker.match_type C.nat C.below) ha
    zeroTyped succTyped
  have normal := convert_eq matched (NatAddWorker.match_beta C.nat C.below ha (by beta_type))
  have applied : env.IsDefEq 0 context
      (.app (NatMatcherReduction.call one NatAddMatcher.matcher.name matchMotive (.bvar 0) zero
        zeroBranch succBranch) (.bvar 1))
      (.app (.app zeroBranch (.bvar 0)) (.bvar 1)) number := VEnv.IsDefEq.appDF normal hh
  have first := apply_lambda_right hz (by beta_type) ha
  have second := apply_lambda_right first (by beta_type) hh
  exact (unfold_rule C matcherLookup hctx definition (by beta_type) hh ha).trans (applied.trans second)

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

/-- Newest-first successor context: operand, successor history, predecessor. -/
def succContext : List VExpr := [number, history (NatRecursorReduction.successor (.bvar 0)), number]

include C matcherLookup casesLookup in
private theorem succ_open (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.IsDefEq 0 succContext (call (NatRecursorReduction.successor (.bvar 2)) (.bvar 1) (.bvar 0))
      (NatRecursorReduction.successor (.app (projection (.bvar 2) (.bvar 1)) (.bvar 0))) number := by
  have nat := C.nat
  have succ := C.succ
  have below := C.below
  have hctx : OnCtx succContext (env.IsType 0) :=
    ⟨⟨⟨trivial, _, number_type C.nat⟩, _, history_type_one C.nat C.below (by beta_type)⟩,
      _, number_type C.nat⟩
  have ha : env.HasType 0 succContext (.bvar 0) number := by beta_type
  have hn : env.HasType 0 succContext (.bvar 2) number := by beta_type
  have hh : env.HasType 0 succContext (.bvar 1)
      (history (NatRecursorReduction.successor (.bvar 2))) := by beta_type
  obtain ⟨zeroTyped, succTyped⟩ := cases_typed C hctx
  have matched := NatMatcherReduction.succ_rule C.nat C.zero C.succ C.recursor casesLookup
    C.ordered hctx NatAddMatcher.matcher.name matcherEquation casesEquation C.succEquation
    (by decide) (NatAddWorker.match_type C.nat C.below) ha hn zeroTyped succTyped
  have normal := convert_eq matched
    (NatAddWorker.match_beta C.nat C.below ha (by beta_type))
  have applied : env.IsDefEq 0 succContext
      (.app (NatMatcherReduction.call one NatAddMatcher.matcher.name matchMotive (.bvar 0)
        (NatRecursorReduction.successor (.bvar 2)) zeroBranch succBranch) (.bvar 1))
      (.app (.app (.app succBranch (.bvar 0)) (.bvar 2)) (.bvar 1)) number :=
    VEnv.IsDefEq.appDF normal hh
  have hb := NatAddWorker.successor_body C.nat C.zero C.succ C.recursor C.punit C.pprod C.fst C.below
    (Γ := []) C.ordered trivial C.belowEquation C.succEquation
  have hi : env.HasType 0 [number, number]
      (.lam (history (NatRecursorReduction.successor (.bvar 0)))
        (NatRecursorReduction.successor (.app (projection (.bvar 1) (.bvar 0)) (.bvar 2))))
      (resultFunction (NatRecursorReduction.successor (.bvar 0))) :=
    VEnv.HasType.lam (history_type_one C.nat C.below (by beta_type)) hb
  have hj := VEnv.HasType.lam (number_type C.nat) hi
  have hbranch := NatAddWorker.successor_typed C.nat C.zero C.succ C.recursor C.punit C.pprod
    C.fst C.below C.ordered hctx C.belowEquation C.succEquation
  have first := apply_lambda_right hbranch (hj.weakR C.ordered (by repeat constructor!) succContext) ha
  have hia := VEnv.HasType.instN C.ordered (.succ .zero)
    (hi.weakR C.ordered (by repeat constructor!) succContext) ha
  have second := apply_lambda_right first hia hn
  have hba := VEnv.HasType.instN C.ordered (.succ (.succ .zero))
    (hb.weakR C.ordered (by repeat constructor!) succContext) ha
  have hban := VEnv.HasType.instN C.ordered (.succ .zero) hba hn
  have third := apply_lambda_right second hban hh
  exact (unfold_rule C matcherLookup hctx definition (by beta_type) hh ha).trans
    (applied.trans third)

include C matcherLookup casesLookup in
/-- The successor worker reads the preceding result from its history and increments it. -/
theorem succ_rule {Γ : List VExpr} {n h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (hn : env.HasType 0 Γ n number)
    (hh : env.HasType 0 Γ h (history (NatRecursorReduction.successor n)))
    (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (call (NatRecursorReduction.successor n) h a)
      (NatRecursorReduction.successor (.app (projection n h) a)) number := by
  have succ := C.succ
  have source := succ_open C matcherLookup casesLookup definition matcherEquation casesEquation
  let args := ((VExpr.Subst.id.cons n).cons h).cons a
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args succContext :=
    .cons (.cons (.cons .nil (number_type C.nat) hn)
      (history_type_one C.nat C.below (by beta_type)) hh) (number_type C.nat) ha
  have out := source.subst C.ordered typed contextWF
  simpa [call, projection, ProductProjectionTyping.firstCall, expandedHistory,
    NatRecursorReduction.recursorAt, NatRecursorReduction.successor, history, NatBelowInstances.application,
    motive, arrow, number, args, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
    VExpr.lift, VExpr.liftN, liftVar] using out

end VibeMath.Research.NatAddWorkerReduction
