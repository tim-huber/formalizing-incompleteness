import Research.ConstantRenaming
import Research.FinitePermutation

/-! Renaming entire core environments by a permutation of global names. -/

open Lean4Lean

namespace VibeMath.Research.ConstantRenaming

/-- Collect constant references in traversal order, retaining duplicates and ignoring bound
variables and universe expressions. -/
def names : VExpr → List Lean.Name
  | .bvar _ | .sort _ => []
  | .const n _ => [n]
  | .app f a | .lam f a | .forallE f a => names f ++ names a

theorem expr_fixed (ρ : Lean.Name → Lean.Name) (e : VExpr)
    (h : ∀ n ∈ names e, ρ n = n) : expr ρ e = e := by
  induction e <;> simp_all [names, expr]

@[simp] theorem expr_id (e : VExpr) : expr id e = e :=
  expr_fixed id e (fun _ _ => rfl)

@[simp] theorem expr_comp (ρ σ : Lean.Name → Lean.Name) (e : VExpr) :
    expr ρ (expr σ e) = expr (ρ ∘ σ) e := by
  induction e <;> simp [expr, *]

variable (ρ : Equiv.Perm Lean.Name)

/-- Transport an environment along a name equivalence: look up constants through its inverse and map
each original equation forward. -/
def environment (env : VEnv) : VEnv where
  constants n := (env.constants (ρ.symm n)).map (constant ρ)
  defeqs df' := ∃ df, env.defeqs df ∧ equation ρ df = df'

theorem maps (env : VEnv) : Maps ρ env (environment ρ env) where
  constants {name ci} h := by simp [environment, h]
  equations h := ⟨_, h, rfl⟩

@[simp] theorem constants (env : VEnv) (n : Lean.Name) :
    (environment ρ env).constants (ρ n) = (env.constants n).map (constant ρ) := by
  simp [environment]

theorem addDefEq (env : VEnv) (df : VDefEq) :
    environment ρ (env.addDefEq df) = (environment ρ env).addDefEq (equation ρ df) := by
  apply VEnv.ext
  · rfl
  · funext d
    apply propext
    simp [environment, VEnv.addDefEq, eq_comm]

theorem addConst {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') :
    (environment ρ env).addConst (ρ n) (constant ρ ci) = some (environment ρ env') := by
  unfold VEnv.addConst at h
  cases hn : env.constants n with
  | some value => simp [hn] at h
  | none =>
    simp only [hn] at h
    cases h
    unfold VEnv.addConst
    rw [constants, hn]
    simp only [Option.map_none]
    congr 1
    apply VEnv.ext
    · funext query
      simp only [environment]
      by_cases he : ρ n = query
      · subst query; simp
      · have hne : n ≠ ρ.symm query := fun h => he (by rw [h]; simp)
        simp [he, hne]
    · rfl

theorem ordered {env : VEnv} (h : env.Ordered) : (environment ρ env).Ordered := by
  induction h with
  | empty =>
    have he : environment ρ ∅ = ∅ := by
      apply VEnv.ext
      · funext n; rfl
      · funext df
        apply propext
        change (∃ d, False ∧ equation ρ d = df) ↔ False
        simp
    rw [he]
    exact .empty
  | const _ hw ha ih => exact .const ih (constant_wf ρ (maps ρ _) hw) (addConst ρ ha)
  | defeq _ hw ih =>
    rw [addDefEq]
    exact .defeq ih (equation_wf ρ (maps ρ _) hw)

end VibeMath.Research.ConstantRenaming
