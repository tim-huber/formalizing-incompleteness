import Research.NatArithmeticWorkerReduction
import Research.NatMulWorker
import Research.NatAddReduction

/-! The native multiplication worker returns zero at zero and adds the other operand to
the previous result at a successor. All unfolding and matching steps are derived
inside the core, including history conversions. -/

open Lean4Lean

namespace VibeMath.Research.NatMulWorkerReduction

open BetaTyping NatArithmeticHistory
open NatBelowDefinition (number)
open NatRecursorReduction (zero)
open NatMulWorker (worker zeroBranch succBranch)
open NatAddWorker (matchMotive zeroBranchType succBranchType)
open NatAddReduction (addition)

/-- Apply the native worker to its recursion index, history, and other operand. -/
def call (n h a : VExpr) : VExpr := .app (.app (.app (.const worker.name []) n) h) a
/-- Newest-first context: the other operand and the zero-index recursion history. -/
def context : List VExpr := [number, history zero]

variable {env : VEnv} (C : NatBrecOnInstances.Interface env)
    (matcherLookup : env.constants NatMulMatcher.matcher.name = some NatMulMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)

/-- The native multiplication worker is an instance of the shared compiled worker shape. -/
def shape : NatArithmeticWorkerReduction.Worker where
  name := worker.name
  matcherName := NatMulMatcher.matcher.name
  zeroBranch := zeroBranch
  succBranch := succBranch
  zeroClosed := by repeat constructor!
  succClosed := by repeat constructor!
  zeroUniverses := rfl
  succUniverses := rfl

/-- Native exported data agrees with the generic declaration, including its entire body. -/
theorem shape_declaration : shape.declaration = worker := rfl

include C addLookup in
private theorem branches : shape.Checked env where
  zero Γ _ := NatMulWorker.zero_typed C.nat C.zero C.below (Γ := Γ)
  successor Γ hctx := NatMulWorker.successor_typed C.nat C.zero C.succ C.recursor C.punit C.pprod
    C.fst C.below addLookup (Γ := Γ) C.ordered hctx C.belowEquation C.succEquation

include C addLookup matcherLookup in
/-- Unfold multiplication's worker using the shared computation proof. -/
theorem unfold_rule {Γ : List VExpr} {n h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs worker.toDefEq)
    (hn : env.HasType 0 Γ n number) (hh : env.HasType 0 Γ h (history n))
    (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (call n h a)
      (.app (NatMatcherReduction.call one NatMulMatcher.matcher.name matchMotive a n
        zeroBranch succBranch) h) number :=
  NatArithmeticWorkerReduction.unfold_rule shape C (branches C addLookup) matcherLookup
    contextWF definition hn hh ha

include C addLookup matcherLookup casesLookup in
private theorem zero_open (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatMulMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.IsDefEq 0 context (call zero (.bvar 1) (.bvar 0)) zero number := by
  have nat := C.nat
  have zeroLookup := C.zero
  have below := C.below
  have hctx : OnCtx context (env.IsType 0) :=
    ⟨⟨trivial, _, history_type_one C.nat C.below (by beta_type)⟩, _, by beta_type⟩
  have ha : env.HasType 0 context (.bvar 0) number := by beta_type
  have hh : env.HasType 0 context (.bvar 1) (history zero) := by beta_type
  have hz : env.HasType 0 context zeroBranch zeroBranchType :=
    NatMulWorker.zero_typed C.nat C.zero C.below
  have selected := NatArithmeticWorkerReduction.zero_rule shape C (branches C addLookup)
    matcherLookup casesLookup hctx definition matcherEquation casesEquation hh ha
  have first := apply_lambda_right hz (by beta_type) ha
  have second := apply_lambda_right first (by beta_type) hh
  exact selected.trans second

include C addLookup matcherLookup casesLookup in
/-- The zero computation is independent of the supplied, well-typed empty history. -/
theorem zero_rule {Γ : List VExpr} {h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatMulMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (hh : env.HasType 0 Γ h (history zero)) (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (call zero h a) zero number := by
  have zeroLookup := C.zero
  have source := zero_open C matcherLookup casesLookup addLookup definition matcherEquation casesEquation
  let args := (VExpr.Subst.id.cons h).cons a
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args context :=
    .cons (.cons .nil (history_type_one C.nat C.below (by beta_type)) hh)
      (number_type C.nat) ha
  have out := source.subst C.ordered typed contextWF
  simpa [call, zero, number, args, VExpr.subst, VExpr.Subst.cons] using out

/-- Newest-first successor context: operand, successor history, predecessor. -/
def succContext : List VExpr := [number, history (NatRecursorReduction.successor (.bvar 0)), number]

include C addLookup matcherLookup casesLookup in
private theorem succ_open (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatMulMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq) :
    env.IsDefEq 0 succContext (call (NatRecursorReduction.successor (.bvar 2)) (.bvar 1) (.bvar 0))
      (addition (.app (projection (.bvar 2) (.bvar 1)) (.bvar 0)) (.bvar 0)) number := by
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
  have selected := NatArithmeticWorkerReduction.succ_rule shape C (branches C addLookup)
    matcherLookup casesLookup hctx definition matcherEquation casesEquation hn hh ha
  have hb := NatMulWorker.successor_body C.nat C.zero C.succ C.recursor C.punit C.pprod C.fst C.below addLookup
    (Γ := []) C.ordered trivial C.belowEquation C.succEquation
  have hi : env.HasType 0 [number, number]
      (.lam (history (NatRecursorReduction.successor (.bvar 0)))
        (addition (.app (projection (.bvar 1) (.bvar 0)) (.bvar 2)) (.bvar 2)))
      (resultFunction (NatRecursorReduction.successor (.bvar 0))) :=
    VEnv.HasType.lam (history_type_one C.nat C.below (by beta_type)) hb
  have hj := VEnv.HasType.lam (number_type C.nat) hi
  have hbranch := NatMulWorker.successor_typed C.nat C.zero C.succ C.recursor C.punit C.pprod
    C.fst C.below addLookup (Γ := succContext) C.ordered hctx C.belowEquation C.succEquation
  have first := apply_lambda_right hbranch (hj.weakR C.ordered (by repeat constructor!) succContext) ha
  have hia := VEnv.HasType.instN C.ordered (.succ .zero)
    (hi.weakR C.ordered (by repeat constructor!) succContext) ha
  have second := apply_lambda_right first hia hn
  have hba := VEnv.HasType.instN C.ordered (.succ (.succ .zero))
    (hb.weakR C.ordered (by repeat constructor!) succContext) ha
  have hban := VEnv.HasType.instN C.ordered (.succ .zero) hba hn
  have third := apply_lambda_right second hban hh
  exact selected.trans third

include C addLookup matcherLookup casesLookup in
/-- The successor worker reads the preceding result from its history and adds the other operand. -/
theorem succ_rule {Γ : List VExpr} {n h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatMulMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (hn : env.HasType 0 Γ n number)
    (hh : env.HasType 0 Γ h (history (NatRecursorReduction.successor n)))
    (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (call (NatRecursorReduction.successor n) h a)
      (addition (.app (projection n h) a) a) number := by
  have succ := C.succ
  have source := succ_open C matcherLookup casesLookup addLookup definition matcherEquation casesEquation
  let args := ((VExpr.Subst.id.cons n).cons h).cons a
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args succContext :=
    .cons (.cons (.cons .nil (number_type C.nat) hn)
      (history_type_one C.nat C.below (by beta_type)) hh) (number_type C.nat) ha
  have out := source.subst C.ordered typed contextWF
  simpa [call, addition, projection, ProductProjectionTyping.firstCall, expandedHistory,
    NatRecursorReduction.recursorAt, NatRecursorReduction.successor, history, NatBelowInstances.application,
    motive, arrow, number, args, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
    VExpr.lift, VExpr.liftN, liftVar] using out

end VibeMath.Research.NatMulWorkerReduction
