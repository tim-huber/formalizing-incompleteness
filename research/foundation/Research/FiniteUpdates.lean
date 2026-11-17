import Research.FiniteCertificates

/-! Shared finite constant insertion and equation updates, independent of the
admission policy. These operations preserve the exact abstract environment API. -/

open Lean4Lean

namespace VibeMath.Research.FiniteAdmission

open FiniteCertificates

/-- Insert a constant header only if its name is absent; return `none` on a collision. -/
def addConstant (objects : List VObject) (name : Lean.Name) (ci : VConstant) :
    Option (List VObject) :=
  match lookupConstant objects name with
  | none => some (VObject.const name ci :: objects)
  | some _ => none

theorem equation_environment (objects : List VObject) (df : VDefEq) :
    environment (.defeq df :: objects) = (environment objects).addDefEq df := by
  apply VEnv.ext
  · funext name
    rfl
  · funext equation
    apply propext
    simp [environment, VEnv.addDefEq]

theorem addConstant_correct (objects : List VObject) (name : Lean.Name) (ci : VConstant) :
    (addConstant objects name ci).map environment =
      (environment objects).addConst name ci := by
  unfold addConstant VEnv.addConst
  change (match lookupConstant objects name with
    | none => some (VObject.const name ci :: objects)
    | some _ => none).map environment = _
  cases h : lookupConstant objects name with
  | some value => simp [environment, h]
  | none =>
    simp only [environment, h, Option.map_some]
    congr 1
    apply VEnv.ext
    · funext query
      rfl
    · funext df
      apply propext
      simp

theorem addConstant_realize {objects : List VObject} {name : Lean.Name} {ci : VConstant}
    {env' : VEnv} (h : (environment objects).addConst name ci = some env') :
    ∃ objects', addConstant objects name ci = some objects' ∧ environment objects' = env' := by
  rw [← addConstant_correct] at h
  exact Option.map_eq_some_iff.mp h

theorem addConstant_fresh (objects : List VObject) (name : Lean.Name) (ci : VConstant)
    (fresh : lookupConstant objects name = none) :
    (environment objects).addConst name ci =
      some (environment (.const name ci :: objects)) := by
  rw [← addConstant_correct]
  simp [addConstant, fresh]

end VibeMath.Research.FiniteAdmission
