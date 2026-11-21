import Research.NatBrecOnDefinition
import Research.ProductReduction

/-! Computation of the native course-of-values recursor. Unfolding uses its
already checked body; later computation follows the primitive Nat recursion
and product projection equations rather than postulating new reduction rules. -/

open Lean4Lean

namespace VibeMath.Research.NatBrecOnReduction

open NatBrecOnGo BetaTyping
open NatBelowDefinition (number level below)
open NatBelowReduction (motiveType application zero)

/-- Apply the helper to its motive, index, and course-of-values function. -/
def goCall (m n f : VExpr) : VExpr :=
  .app (.app (.app (.const ``Nat.brecOn.go [.param 0]) m) n) f

/-- The primitive recursion step, abstracting its index and previous result/history pair. -/
def branch (m f : VExpr) : VExpr := .lam number
  (.lam (resultType m.lift (.bvar 0))
    (stepBody (m.liftN 2) (f.liftN 2) (.bvar 1) (.bvar 0)))

/-- The helper's explicit primitive recursion expansion. -/
def computation (m n f : VExpr) : VExpr :=
  NatRecursorReduction.recursorAt level (recMotive m) (zeroValue m f) (branch m f) n

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (punit : env.constants ``PUnit = some ProductAdmission.punitConstant)
    (unitLookup : env.constants ``PUnit.unit = some ProductAdmission.unitConstant)
    (pprod : env.constants ``PProd = some ProductAdmission.pprodConstant)
    (mkLookup : env.constants ``PProd.mk = some ProductAdmission.mkConstant)
    (belowLookup : env.constants ``Nat.below = some below.toVConstant)

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup in
/-- Unfold the three helper binders in their open motive/index/function context. -/
theorem go_unfold_open (ordered : env.Ordered) (equation : env.defeqs go.toDefEq)
    (belowEquation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation)
    (succEquation : env.defeqs NatAdmission.succEquation) :
    env.IsDefEq 1 context (goCall (.bvar 2) (.bvar 1) (.bvar 0))
      (computation (.bvar 2) (.bvar 1) (.bvar 0)) (resultType (.bvar 2) (.bvar 1)) := by
  have h0 := computation_body nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    belowLookup ordered belowEquation zeroEquation succEquation
  have h1 : env.HasType 1 [number, motiveType] (.lam functionDomain computationBody)
      (.forallE functionDomain (resultType (.bvar 2) (.bvar 1))) :=
    VEnv.HasType.lam (by beta_type) h0
  have h2 : env.HasType 1 [motiveType] (.lam number (.lam functionDomain computationBody))
      (.forallE number (.forallE functionDomain (resultType (.bvar 2) (.bvar 1)))) :=
    VEnv.HasType.lam (by beta_type) h1
  have hm : env.HasType 1 context (.bvar 2) motiveType := by beta_type
  have hn : env.HasType 1 context (.bvar 1) number := by beta_type
  have hf : env.HasType 1 context (.bvar 0) (functionType (.bvar 2)) := by beta_type
  have hδ : env.IsDefEq 1 context (.const ``Nat.brecOn.go [.param 0]) go.value go.type :=
    .extra equation (ls := [.param 0]) (by decide) rfl
  have first := apply_lambda_right hδ (h2.weakR ordered (by repeat constructor!) context) hm
  have h1m := VEnv.HasType.instN ordered (.succ .zero)
    (h1.weakR ordered (by repeat constructor!) context) hm
  have second := apply_lambda_right first h1m hn
  have h0m := VEnv.HasType.instN ordered (.succ (.succ .zero))
    (h0.weakR ordered (by repeat constructor!) context) hm
  have h0mn := VEnv.HasType.instN ordered (.succ .zero) h0m hn
  exact apply_lambda_right second h0mn hf

/-- Substitute a motive, index, and recursion function into the helper context. -/
def arguments (m n f : VExpr) : VExpr.Subst :=
  ((VExpr.Subst.id.cons m).cons n).cons f

include nat belowLookup in
private theorem arguments_typed {Γ : List VExpr} {m n f : VExpr}
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) :
    VEnv.Ctx.SubstEq env 1 Γ (arguments m n f) (arguments m n f) context := by
  have hM : env.HasType 1 [] motiveType (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    by beta_type
  have hF : env.HasType 1 [number, motiveType] functionDomain
      (.sort (.imax (.succ .zero) (.imax level (.param 0)))) := by beta_type
  refine .cons (.cons (.cons .nil hM hm) (by beta_type) hn) hF ?_
  simpa [VEnv.HasType, functionDomain, functionType, application, number, arguments, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift,
    VExpr.liftN, liftVar, VExpr.liftN_liftN] using hf

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup in
/-- Unfold the helper at arbitrary well-typed arguments in a well-formed context. -/
theorem go_unfold_rule {Γ : List VExpr} {m n f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs go.toDefEq)
    (belowEquation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) :
    env.IsDefEq 1 Γ (goCall m n f) (computation m n f) (resultType m n) := by
  have source := go_unfold_open nat zeroLookup succLookup recLookup punit unitLookup pprod
    mkLookup belowLookup ordered equation belowEquation zeroEquation succEquation
  have out := source.subst ordered (arguments_typed nat belowLookup hm hn hf) contextWF
  simpa [goCall, computation, NatRecursorReduction.recursorAt, branch, recMotive,
    resultType, NatBelowReduction.product, application, zeroValue, stepBody, pair,
    unit, NatBelowReduction.unitType, zero, NatRecursorReduction.successor, number, arguments, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift,
    VExpr.liftN, liftVar, VExpr.liftN_liftN, VExpr.liftN'_liftN_lo] using out

include nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup in
private theorem branch_typed {Γ : List VExpr} {m n f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (belowEquation : env.defeqs below.toDefEq)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) :
    env.HasType 1 Γ (branch m f) (NatRecursorReduction.stepType (recMotive m)) := by
  have source := rec_step_typed nat zeroLookup succLookup recLookup punit pprod mkLookup
    belowLookup ordered belowEquation succEquation
  have out := source.subst ordered (arguments_typed nat belowLookup hm hn hf) contextWF
  simpa [branch, stepValue, NatRecursorReduction.stepType, NatRecursorReduction.successor,
    recMotive, resultType, NatBelowReduction.product, application, stepBody, pair,
    number, NatRecursorReduction.number, arguments, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
    ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN, VExpr.liftN'_liftN_lo] using out

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup in
/-- At zero, the helper produces the first result paired with the empty history. -/
theorem go_zero_rule {Γ : List VExpr} {m f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs go.toDefEq)
    (belowEquation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hf : env.HasType 1 Γ f (functionType m)) :
    env.IsDefEq 1 Γ (goCall m zero f) (zeroValue m f) (resultType m zero) := by
  have hz : env.HasType 1 Γ zero number := by beta_type
  have hmotive : env.HasType 1 Γ (recMotive m) (.forallE number (.sort level)) :=
    VEnv.HasType.lam (by beta_type) (motive_body pprod belowLookup ordered hm)
  have hbase := zero_typed nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    ordered contextWF belowEquation zeroEquation hm hf
  have hb := convert hbase (motive_beta pprod belowLookup ordered hm hz).symm
  have hs := branch_typed nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup
    ordered contextWF belowEquation succEquation hm hz hf
  have hrec := NatRecursorReduction.zero_rule nat zeroLookup succLookup recLookup
    ordered contextWF zeroEquation (by decide) hmotive hb hs
  exact (go_unfold_rule nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    belowLookup ordered contextWF equation belowEquation zeroEquation succEquation hm hz hf).trans
    (convert_eq hrec (motive_beta pprod belowLookup ordered hm hz))

/-- Extend the helper context with a previous result/history pair. -/
def stepContext : List VExpr := resultType (.bvar 2) (.bvar 1) :: context

include nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup in
private theorem branch_beta_open (ordered : env.Ordered)
    (belowEquation : env.defeqs below.toDefEq)
    (succEquation : env.defeqs NatAdmission.succEquation) :
    env.IsDefEq 1 stepContext
      (.app (.app (branch (.bvar 3) (.bvar 1)) (.bvar 2)) (.bvar 0))
      (stepBody (.bvar 3) (.bvar 1) (.bvar 2) (.bvar 0))
      (resultType (.bvar 3) (NatRecursorReduction.successor (.bvar 2))) := by
  have hctx : OnCtx stepContext (env.IsType 1) :=
    ⟨⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩
  have hb : env.HasType 1
      (resultType (.bvar 4) (.bvar 0) :: number :: stepContext)
      (stepBody (.bvar 5) (.bvar 3) (.bvar 1) (.bvar 0))
      (resultType (.bvar 5) (NatRecursorReduction.successor (.bvar 1))) :=
    step_typed nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup
      ordered ⟨⟨hctx, _, by beta_type⟩, _, by beta_type⟩ belowEquation succEquation
      (by beta_type) (by beta_type) (by beta_type) (by beta_type)
  have hi := VEnv.HasType.lam (by beta_type) hb
  have hbwhole := VEnv.HasType.lam (by beta_type) hi
  have hn : env.HasType 1 stepContext (.bvar 2) number := by beta_type
  have hih : env.HasType 1 stepContext (.bvar 0) (resultType (.bvar 3) (.bvar 2)) := by beta_type
  have first := apply_lambda_right hbwhole hi hn
  have hbn := VEnv.HasType.instN ordered (.succ .zero) hb hn
  exact apply_lambda_right first hbn hih

include nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup in
private theorem branch_beta {Γ : List VExpr} {m n f ih : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (belowEquation : env.defeqs below.toDefEq)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) (hih : env.HasType 1 Γ ih (resultType m n)) :
    env.IsDefEq 1 Γ (.app (.app (branch m f) n) ih) (stepBody m f n ih)
      (resultType m (NatRecursorReduction.successor n)) := by
  have args : VEnv.Ctx.SubstEq env 1 Γ ((arguments m n f).cons ih)
      ((arguments m n f).cons ih) stepContext := by
    refine .cons (arguments_typed nat belowLookup hm hn hf) (by beta_type) ?_
    simpa [VEnv.HasType, resultType, NatBelowReduction.product, application, arguments,
      VExpr.subst, VExpr.Subst.cons] using hih
  have source := branch_beta_open nat zeroLookup succLookup recLookup punit pprod mkLookup
    belowLookup ordered belowEquation succEquation
  have out := source.subst ordered args contextWF
  simpa [branch, resultType, NatBelowReduction.product, application, stepBody, pair,
    NatRecursorReduction.successor, number, arguments, VExpr.subst, VExpr.Subst.cons,
    VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN, liftVar,
    VExpr.liftN_liftN, VExpr.liftN'_liftN_lo] using out

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup in
/-- At a successor, the previous helper result becomes the new recursion history. -/
theorem go_succ_rule {Γ : List VExpr} {m n f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs go.toDefEq)
    (belowEquation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) :
    env.IsDefEq 1 Γ (goCall m (NatRecursorReduction.successor n) f)
      (stepBody m f n (computation m n f)) (resultType m (NatRecursorReduction.successor n)) := by
  have hz : env.HasType 1 Γ zero number := by beta_type
  have hsn : env.HasType 1 Γ (NatRecursorReduction.successor n) number :=
    VEnv.HasType.app (VEnv.HasType.const succLookup (by decide) rfl) hn
  have hmotive : env.HasType 1 Γ (recMotive m) (.forallE number (.sort level)) :=
    VEnv.HasType.lam (by beta_type) (motive_body pprod belowLookup ordered hm)
  have hbase := zero_typed nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    ordered contextWF belowEquation zeroEquation hm hf
  have hb := convert hbase (motive_beta pprod belowLookup ordered hm hz).symm
  have hs := branch_typed nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup
    ordered contextWF belowEquation succEquation hm hn hf
  have hrec := NatRecursorReduction.succ_rule nat zeroLookup succLookup recLookup
    ordered contextWF succEquation (by decide) hmotive hb hs hn
  have previous := go_unfold_rule nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    belowLookup ordered contextWF equation belowEquation zeroEquation succEquation hm hn hf
  have hbeta := branch_beta nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup
    ordered contextWF belowEquation succEquation hm hn hf previous.hasType.2
  exact (go_unfold_rule nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    belowLookup ordered contextWF equation belowEquation zeroEquation succEquation hm hsn hf).trans
    ((convert_eq hrec (motive_beta pprod belowLookup ordered hm hsn)).trans hbeta)

/-- Apply the public course-of-values recursor. -/
def brecCall (m n f : VExpr) : VExpr :=
  .app (.app (.app (.const ``Nat.brecOn [.param 0]) m) n) f

/-- Project the current value from the helper's result/history pair. -/
def projection (m n p : VExpr) : VExpr :=
  ProductProjectionTyping.firstCall (.param 0) level (.app m n) (application m n) p

variable (goLookup : env.constants ``Nat.brecOn.go = some go.toVConstant)
    (fstLookup : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant)
    (prodRecLookup : env.constants ``PProd.rec = some ProductAdmission.prodRecConstant)
    (casesLookup : env.constants ``PProd.casesOn = some ProductDefinitions.casesOn.toVConstant)

include nat belowLookup goLookup fstLookup in
/-- The public wrapper is exactly the first projection of the helper. -/
theorem brec_unfold_open (equation : env.defeqs NatBrecOnDefinition.brecOn.toDefEq) :
    env.IsDefEq 1 context (brecCall (.bvar 2) (.bvar 1) (.bvar 0))
      (projection (.bvar 2) (.bvar 1) (goCall (.bvar 2) (.bvar 1) (.bvar 0)))
      (.app (.bvar 2) (.bvar 1)) := by
  have hδ : env.IsDefEq 1 context (.const ``Nat.brecOn [.param 0])
      NatBrecOnDefinition.brecOn.value NatBrecOnDefinition.brecOn.type :=
    .extra equation (ls := [.param 0]) (by decide) rfl
  have first := apply_lambda_right (a := .bvar 2) hδ (by beta_type) (by beta_type)
  have second := apply_lambda_right (a := .bvar 1) first (by beta_type) (by beta_type)
  exact apply_lambda_right (a := .bvar 0) second (by beta_type) (by beta_type)

include nat belowLookup goLookup fstLookup in
theorem brec_unfold_rule {Γ : List VExpr} {m n f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs NatBrecOnDefinition.brecOn.toDefEq)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) :
    env.IsDefEq 1 Γ (brecCall m n f) (projection m n (goCall m n f)) (.app m n) := by
  have source := brec_unfold_open nat belowLookup goLookup fstLookup equation
  have out := source.subst ordered (arguments_typed nat belowLookup hm hn hf) contextWF
  simpa [brecCall, projection, ProductProjectionTyping.firstCall, goCall, application,
    arguments, VExpr.subst, VExpr.Subst.cons] using out

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup
    goLookup fstLookup prodRecLookup casesLookup in
/-- The public recursor at zero calls its function with the empty history. -/
theorem zero_rule {Γ : List VExpr} {m f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1))
    (brecEquation : env.defeqs NatBrecOnDefinition.brecOn.toDefEq)
    (goEquation : env.defeqs go.toDefEq) (belowEquation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (fstEquation : env.defeqs ProductDefinitions.fst.toDefEq)
    (casesEquation : env.defeqs ProductDefinitions.casesOn.toDefEq)
    (prodEquation : env.defeqs ProductAdmission.prodEquation)
    (hm : env.HasType 1 Γ m motiveType) (hf : env.HasType 1 Γ f (functionType m)) :
    env.IsDefEq 1 Γ (brecCall m zero f) (.app (.app f zero) unit) (.app m zero) := by
  have hz : env.HasType 1 Γ zero number := by beta_type
  have hA := VEnv.HasType.app hm hz
  have hB := NatBelowReduction.zero_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF belowEquation zeroEquation hm
  have hgo := go_zero_rule nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    belowLookup ordered contextWF goEquation belowEquation zeroEquation succEquation hm hf
  have hprojection := ProductProjectionTyping.first_congr fstLookup
    (by decide) (by decide) hA hB hgo
  have hunit : env.HasType 1 Γ unit NatBelowReduction.unitType := by beta_type
  have hvalue := function_eval hf hz (convert hunit hB.symm)
  have hfirst := ProductReduction.first_rule pprod mkLookup prodRecLookup casesLookup
    (u := .param 0) (v := level) ordered contextWF fstEquation casesEquation prodEquation (by decide) (by decide)
    hA (by beta_type) hvalue hunit
  exact (brec_unfold_rule nat belowLookup goLookup fstLookup ordered contextWF brecEquation
    hm hz hf).trans (hprojection.trans hfirst)

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup
    goLookup fstLookup prodRecLookup casesLookup in
/-- At a successor, the public recursor passes the preceding result/history pair
from the primitive computation to its function. -/
theorem succ_rule {Γ : List VExpr} {m n f : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1))
    (brecEquation : env.defeqs NatBrecOnDefinition.brecOn.toDefEq)
    (goEquation : env.defeqs go.toDefEq) (belowEquation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation)
    (succEquation : env.defeqs NatAdmission.succEquation)
    (fstEquation : env.defeqs ProductDefinitions.fst.toDefEq)
    (casesEquation : env.defeqs ProductDefinitions.casesOn.toDefEq)
    (prodEquation : env.defeqs ProductAdmission.prodEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hf : env.HasType 1 Γ f (functionType m)) :
    env.IsDefEq 1 Γ (brecCall m (NatRecursorReduction.successor n) f)
      (.app (.app f (NatRecursorReduction.successor n)) (goCall m n f))
      (.app m (NatRecursorReduction.successor n)) := by
  have hsn : env.HasType 1 Γ (NatRecursorReduction.successor n) number :=
    VEnv.HasType.app (VEnv.HasType.const succLookup (by decide) rfl) hn
  have hA := VEnv.HasType.app hm hsn
  have hB := NatBelowReduction.succ_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF belowEquation succEquation hm hn
  have hgo := go_succ_rule nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    belowLookup ordered contextWF goEquation belowEquation zeroEquation succEquation hm hn hf
  have hprojection := ProductProjectionTyping.first_congr fstLookup
    (by decide) (by decide) hA hB hgo
  have previous := go_unfold_rule nat zeroLookup succLookup recLookup punit unitLookup pprod
    mkLookup belowLookup ordered contextWF goEquation belowEquation zeroEquation succEquation hm hn hf
  have hvalue := function_eval hf hsn (convert previous.hasType.2 hB.symm)
  have hfirst := ProductReduction.first_rule pprod mkLookup prodRecLookup casesLookup
    (u := .param 0) (v := level) ordered contextWF fstEquation casesEquation prodEquation (by decide) (by decide)
    hA hB.hasType.2 hvalue previous.hasType.2
  have recursiveCall : env.IsDefEq 1 Γ
      (.app (.app f (NatRecursorReduction.successor n)) (computation m n f))
      (.app (.app f (NatRecursorReduction.successor n)) (goCall m n f))
      (.app m (NatRecursorReduction.successor n)) := by
    simpa only [VExpr.inst_lift] using VEnv.IsDefEq.appDF
      (function_apply hf hsn) (convert_eq previous.symm hB.symm)
  exact (brec_unfold_rule nat belowLookup goLookup fstLookup ordered contextWF brecEquation
    hm hsn hf).trans (hprojection.trans (hfirst.trans recursiveCall))

/-- The closed zero computation equation in native declaration syntax. -/
def zeroEquation : VDefEq := vdefeq((m : Nat → Sort u)
  (f : (n : Nat) → @Nat.below m n → m n) =>
    @Nat.brecOn m Nat.zero f ≡ f Nat.zero PUnit.unit)

/-- The closed successor equation uses the native helper as its previous history. -/
def succEquation : VDefEq := vdefeq((m : Nat → Sort u) (n : Nat)
  (f : (k : Nat) → @Nat.below m k → m k) =>
    @Nat.brecOn m (Nat.succ n) f ≡ f (Nat.succ n) (@Nat.brecOn.go m n f))

set_option maxRecDepth 6000 in
/-- The zero equation holds in the already constructed concrete environment. -/
theorem base_zero : (FiniteCertificates.environment NatBrecOnDefinition.objects).IsDefEq
    zeroEquation.uvars [] zeroEquation.lhs zeroEquation.rhs zeroEquation.type := by
  refine VEnv.IsDefEq.lamDF (by beta_type) (VEnv.IsDefEq.lamDF (by beta_type) ?_)
  exact zero_rule rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    NatBrecOnDefinition.base_ordered ⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by beta_type) (by beta_type)

set_option maxRecDepth 6000 in
/-- The successor equation holds in the same concrete environment. -/
theorem base_succ : (FiniteCertificates.environment NatBrecOnDefinition.objects).IsDefEq
    succEquation.uvars [] succEquation.lhs succEquation.rhs succEquation.type := by
  refine VEnv.IsDefEq.lamDF (by beta_type)
    (VEnv.IsDefEq.lamDF (by beta_type) (VEnv.IsDefEq.lamDF (by beta_type) ?_))
  exact succ_rule rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    NatBrecOnDefinition.base_ordered
    ⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by beta_type) (by beta_type) (by beta_type)

end VibeMath.Research.NatBrecOnReduction
