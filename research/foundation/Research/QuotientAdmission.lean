import Lean4Lean.Theory.Quot
import Lean4Lean.Theory.Typing.Meta

/-!
The completed quotient-admission proof, imported independently of the upstream
inductive-admission placeholders. The proof follows the upstream QuotLemmas
argument, but its dependency graph contains no Theory.Inductive or Typing.Env.
-/

open Lean4Lean

namespace VibeMath.Research.QuotientAdmission

open VEnv

theorem ordered {env env' : VEnv} (henv : env.Ordered) (hq : env.QuotReady) :
    env.addQuot = some env' → env'.Ordered := by
  refine with_addConst (cis := [.const _ eqConst]) (hcis := ⟨hq, ⟨⟩⟩) henv
    (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨quot, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨_, quot, eq, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨_, _, quot, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨_, _, _, _, eq, _⟩ ⟨⟩
  exact .defeq henv ⟨by type_tac, by type_tac⟩

theorem monotone {env env' : VEnv} (h : env.addQuot = some env') : env ≤ env' := by
  unfold VEnv.addQuot at h
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₄, h₄, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (VEnv.addConst_le h₁).trans ((VEnv.addConst_le h₂).trans
    ((VEnv.addConst_le h₃).trans ((VEnv.addConst_le h₄).trans VEnv.addDefEq_le)))

#print axioms ordered

end VibeMath.Research.QuotientAdmission
