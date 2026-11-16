import Research.BetaTyping

/-!
A proof-producing convenience tactic for core typing with beta and universe conversions.
It uses only typing constructors and the already proved conversion lemmas.
Failure to synthesize a derivation is a tactic failure, never an axiom.
-/

open Lean4Lean
open Lean4Lean.VEnv
open VibeMath.Research.BetaTyping

open Lean Elab Tactic Meta

/-- Fail unless the core typing goal's type is an application of a lambda. -/
elab (name := guardBetaTarget) "guard_beta_target" : tactic => withMainContext do
  let target ← whnf (← getMainTarget)
  unless target.isAppOfArity ``VEnv.IsDefEq 6 do throwError "Expected core typing"
  let ty ← whnf target.getAppArgs.back!
  unless ty.isAppOf ``VExpr.app do throwError "Expected an applied type"
  let fn ← whnf ty.getAppArgs[0]!
  unless fn.isAppOf ``VExpr.lam do throwError "Expected a beta redex"

/-- Fail unless the core typing goal's type is a sort. -/
elab (name := guardCoreSortTarget) "guard_core_sort_target" : tactic => withMainContext do
  let target ← whnf (← getMainTarget)
  unless target.isAppOfArity ``VEnv.IsDefEq 6 do throwError "Expected core typing"
  let ty ← whnf target.getAppArgs.back!
  unless ty.isAppOf ``VExpr.sort do throwError "Expected a sort"

/-- Fail unless the core typing goal's term is an application. -/
elab (name := guardCoreApplication) "guard_core_application" : tactic => withMainContext do
  let target ← whnf (← getMainTarget)
  unless target.isAppOfArity ``VEnv.IsDefEq 6 do throwError "Expected core typing"
  let term ← whnf target.getAppArgs[3]!
  unless term.isAppOf ``VExpr.app do throwError "Expected an application"

/-- Prove universe equivalence by reducing its expression and solving the level arithmetic. -/
elab (name := betaUniverse) "beta_universe" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  unless args.size ≥ 2 do throwError "Expected universe equivalence"
  let left ← reduce args[args.size - 2]!
  let right ← reduce args[args.size - 1]!
  let normalized := mkApp2 (mkConst ``VLevel.Equiv) left right
  let goal ← goal.change normalized
  replaceMainGoal [goal]
  evalTactic (← `(tactic|
    (apply VLevel.equiv_def.mpr; intro ls;
      simp [VLevel.eval, Lean.Nat.imax, Nat.max_comm] <;> omega)))

/-- Apply core typing constructors recursively, without conversion search. -/
syntax (name := betaTypeRaw) "beta_type_raw" : tactic
/-- Construct a core typing derivation using beta and universe conversion when needed. -/
syntax (name := betaType) "beta_type" : tactic

macro_rules
  | `(tactic| beta_type_raw) => `(tactic|
    first
    | refine HasType.forallE (u := ?_) (v := ?_) ?_ ?_ <;> (first | beta_type | skip)
    | refine HasType.sort ?_; decide
    | refine HasType.bvar ?_; lookup_tac
    | refine HasType.app' (A := ?_) (B := ?_) ?_ ?_ ?_ <;> (first | beta_type | rfl | skip)
    | refine HasType.const' (ci := ?_) ?_ ?_ ?_ ?_ <;> (first | assumption | decide | rfl | skip)
    | refine HasType.lam (u := ?_) (B := ?_) ?_ ?_ <;> (first | beta_type | skip))
  | `(tactic| beta_type) => `(tactic|
    first
    | solve | guard_beta_target; refine type_at_beta (u := ?_) ?_ ?_ ?_ <;> (first | beta_type | skip)
    | solve | beta_type_raw
    | solve
      | guard_core_sort_target
        refine VibeMath.Research.BetaTyping.convert (A := ?_) (u := ?_) ?_ ?_ <;>
          (first | beta_type_raw | (refine IsDefEq.sortDF ?_ ?_ ?_ <;> (first | decide | beta_universe)) | skip)
    | solve
      | guard_core_application
        refine VibeMath.Research.BetaTyping.convert (A := ?_) (u := ?_) ?_ ?_ <;>
          (first | beta_type_raw | (refine IsDefEq.beta (B := .sort ?_) ?_ ?_ <;> (first | beta_type_raw | skip)) | skip))
