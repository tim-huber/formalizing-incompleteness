import Research.NatAddWorker
import Research.NatMatcherReduction
import Research.NatBrecOnInstances

/-! Shared reduction of the compiled binary arithmetic worker. The matcher
selects a zero or successor branch; clients then prove the short branch-specific
beta reductions. This captures the common mechanism of native addition and
multiplication without assuming either operation's arithmetic laws. -/

open Lean4Lean

namespace VibeMath.Research.NatArithmeticWorkerReduction

open BetaTyping NatArithmeticHistory
open NatBelowDefinition (number)
open NatRecursorReduction (zero successor)
open NatAddWorker (matchMotive zeroBranchType succBranchType computationBody)

/-- A compiled worker's names and closed branch syntax. -/
structure Worker where
  /-- Name of the compiled worker constant. -/
  name : Lean.Name
  /-- Name of its binary zero/successor matcher. -/
  matcherName : Lean.Name
  /-- Closed branch handling the zero recursion index. -/
  zeroBranch : VExpr
  /-- Closed branch handling a successor and its preceding history. -/
  succBranch : VExpr
  zeroClosed : zeroBranch.Closed
  succClosed : succBranch.Closed
  zeroUniverses : zeroBranch.instL [] = zeroBranch
  succUniverses : succBranch.instL [] = succBranch

/-- The exact three-binder compiled worker shape. Native instances must match this data. -/
def Worker.declaration (W : Worker) : VDefVal :=
  { name := W.name, uvars := 0, type := NatAddWorker.worker.type,
    value := NatAddWorker.workerBody W.matcherName W.zeroBranch W.succBranch }

/-- Apply the worker to index, history, and other operand. -/
def Worker.call (W : Worker) (n h a : VExpr) : VExpr :=
  .app (.app (.app (.const W.name []) n) h) a

/-- Branch typing is established by each client from the checked environment. -/
structure Worker.Checked (W : Worker) (env : VEnv) : Prop where
  zero : ∀ Γ, OnCtx Γ (env.IsType 0) → env.HasType 0 Γ W.zeroBranch zeroBranchType
  successor : ∀ Γ, OnCtx Γ (env.IsType 0) → env.HasType 0 Γ W.succBranch succBranchType

variable {env : VEnv} (W : Worker) (C : NatBrecOnInstances.Interface env)
    (branches : W.Checked env)
    (matcherLookup : env.constants W.matcherName = some NatAddMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)

include C branches matcherLookup in
private theorem unfold_open (definition : env.defeqs W.declaration.toDefEq) :
    env.IsDefEq 0 NatAddWorker.context (W.call (.bvar 2) (.bvar 1) (.bvar 0))
      (.app (NatMatcherReduction.call one W.matcherName matchMotive (.bvar 0) (.bvar 2)
        W.zeroBranch W.succBranch) (.bvar 1)) number := by
  have nat := C.nat
  have below := C.below
  have hctx : OnCtx NatAddWorker.context (env.IsType 0) :=
    ⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩
  have h0 := NatAddWorker.assemble_body C.nat C.zero C.succ C.below W.matcherName matcherLookup
    (branches.zero _ hctx) (branches.successor _ hctx)
  have h1 : env.HasType 0 [history (.bvar 0), number]
      (.lam number (computationBody W.matcherName W.zeroBranch W.succBranch)) arrow :=
    VEnv.HasType.lam (by beta_type) h0
  have h2 : env.HasType 0 [number]
      (.lam (history (.bvar 0))
        (.lam number (computationBody W.matcherName W.zeroBranch W.succBranch)))
      (.forallE (history (.bvar 0)) arrow) := VEnv.HasType.lam (by beta_type) h1
  have hn : env.HasType 0 NatAddWorker.context (.bvar 2) number := by beta_type
  have hh : env.HasType 0 NatAddWorker.context (.bvar 1) (history (.bvar 2)) := by beta_type
  have ha : env.HasType 0 NatAddWorker.context (.bvar 0) number := by beta_type
  have hδ : env.IsDefEq 0 NatAddWorker.context (.const W.name [])
      W.declaration.value W.declaration.type :=
    by
      simpa [Worker.declaration, VDefVal.toDefEq, NatAddWorker.workerBody,
        computationBody, matchMotive, resultFunction, history, NatBelowInstances.application,
        motive, arrow, number, one, VExpr.instL, VLevel.inst,
        W.zeroUniverses, W.succUniverses, NatAddWorker.worker, VLevel.params] using
        (VEnv.IsDefEq.extra (uvars := 0) (Γ := NatAddWorker.context) definition (ls := []) (by simp) rfl)
  have first := apply_lambda_right hδ (h2.weakR C.ordered (by repeat constructor!) NatAddWorker.context) hn
  have h1n := VEnv.HasType.instN C.ordered (.succ .zero)
    (h1.weakR C.ordered (by repeat constructor!) NatAddWorker.context) hn
  have second := apply_lambda_right first h1n hh
  have h0n := VEnv.HasType.instN C.ordered (.succ (.succ .zero))
    (h0.weakR C.ordered (by repeat constructor!) NatAddWorker.context) hn
  have h0nh := VEnv.HasType.instN C.ordered (.succ .zero) h0n hh
  simpa [Worker.call, NatMatcherReduction.call, computationBody, matchMotive,
    resultFunction, history, NatBelowInstances.application, motive, arrow, number,
    VExpr.inst, VExpr.instVar, VExpr.lift, VExpr.liftN, liftVar,
    W.zeroClosed.instN_eq (Nat.zero_le _), W.succClosed.instN_eq (Nat.zero_le _)] using
    apply_lambda_right second h0nh ha

include C branches matcherLookup in
/-- Unfold a worker in an arbitrary well-formed context. -/
theorem unfold_rule {Γ : List VExpr} {n h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs W.declaration.toDefEq)
    (hn : env.HasType 0 Γ n number) (hh : env.HasType 0 Γ h (history n))
    (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (W.call n h a)
      (.app (NatMatcherReduction.call one W.matcherName matchMotive a n
        W.zeroBranch W.succBranch) h) number := by
  have source := unfold_open W C branches matcherLookup definition
  let args := ((VExpr.Subst.id.cons n).cons h).cons a
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args NatAddWorker.context :=
    .cons (.cons (.cons .nil (number_type C.nat) hn)
      (history_type_one C.nat C.below (by beta_type)) hh) (number_type C.nat) ha
  have out := source.subst C.ordered typed contextWF
  have fixed (e : VExpr) (closed : e.Closed) : e.subst args = e :=
    closed.subst_eq (by intro i hi; omega)
  simpa only [Worker.call, NatMatcherReduction.call, VExpr.subst, VExpr.Subst.cons,
    fixed matchMotive (by repeat constructor!), fixed W.zeroBranch W.zeroClosed,
    fixed W.succBranch W.succClosed, number, args] using out

include C branches in
private theorem cases_typed {Γ : List VExpr} (hctx : OnCtx Γ (env.IsType 0)) :
    env.HasType 0 Γ W.zeroBranch (NatMatcherReduction.zeroType matchMotive) ∧
    env.HasType 0 Γ W.succBranch (NatMatcherReduction.succType matchMotive) := by
  have nat := C.nat
  have zeroLookup := C.zero
  have below := C.below
  have zeroTypeEq : env.IsDefEq 0 Γ zeroBranchType (NatMatcherReduction.zeroType matchMotive)
      (.sort (.imax one one)) :=
    VEnv.IsDefEq.forallEDF (number_type C.nat)
      (NatAddWorker.match_beta C.nat C.below (by beta_type) (by beta_type)).symm
  have succTypeEq : env.IsDefEq 0 Γ succBranchType (NatMatcherReduction.succType matchMotive)
      (.sort (.imax one (.imax one one))) := by
    have succ := C.succ
    exact VEnv.IsDefEq.forallEDF (number_type C.nat) (VEnv.IsDefEq.forallEDF (number_type C.nat)
      (NatAddWorker.match_beta C.nat C.below (by beta_type) (by beta_type)).symm)
  exact ⟨convert (branches.zero _ hctx) zeroTypeEq, convert (branches.successor _ hctx) succTypeEq⟩

include C branches matcherLookup casesLookup in
/-- At zero, the worker selects its zero branch and supplies the operand and history. -/
theorem zero_rule {Γ : List VExpr} {h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs W.declaration.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation W.matcherName))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (hh : env.HasType 0 Γ h (history zero)) (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (W.call zero h a) (.app (.app W.zeroBranch a) h) number := by
  have zeroLookup := C.zero
  obtain ⟨zeroTyped, succTyped⟩ := cases_typed W C branches contextWF
  have matched := NatMatcherReduction.zero_rule C.nat C.zero C.succ C.recursor casesLookup
    C.ordered contextWF W.matcherName matcherEquation casesEquation C.zeroEquation
    (by decide) (NatAddWorker.match_type C.nat C.below) ha zeroTyped succTyped
  have normal := convert_eq matched (NatAddWorker.match_beta C.nat C.below ha (by beta_type))
  exact (unfold_rule W C branches matcherLookup contextWF definition (by beta_type) hh ha).trans
    (VEnv.IsDefEq.appDF normal hh)

include C branches matcherLookup casesLookup in
/-- At a successor, the worker supplies the operand, predecessor, and history to its successor branch. -/
theorem succ_rule {Γ : List VExpr} {n h a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs W.declaration.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation W.matcherName))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (hn : env.HasType 0 Γ n number) (hh : env.HasType 0 Γ h (history (successor n)))
    (ha : env.HasType 0 Γ a number) :
    env.IsDefEq 0 Γ (W.call (successor n) h a)
      (.app (.app (.app W.succBranch a) n) h) number := by
  have succ := C.succ
  obtain ⟨zeroTyped, succTyped⟩ := cases_typed W C branches contextWF
  have matched := NatMatcherReduction.succ_rule C.nat C.zero C.succ C.recursor casesLookup
    C.ordered contextWF W.matcherName matcherEquation casesEquation C.succEquation
    (by decide) (NatAddWorker.match_type C.nat C.below) ha hn zeroTyped succTyped
  have hsn := VEnv.HasType.app (VEnv.HasType.const C.succ (ls := []) (by decide) rfl) hn
  have normal := convert_eq matched (NatAddWorker.match_beta C.nat C.below ha hsn)
  exact (unfold_rule W C branches matcherLookup contextWF definition hsn hh ha).trans
    (VEnv.IsDefEq.appDF normal hh)

end VibeMath.Research.NatArithmeticWorkerReduction
