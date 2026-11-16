import Research.SafeAdmission
import Research.FiniteCertificates

/-! Finite data updates corresponding exactly to safe declaration admission. -/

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

/-- Insert the four quotient headers and computation equation, rejecting collisions. Quotient
readiness is checked separately. -/
def addQuotient (objects : List VObject) : Option (List VObject) := do
  let objects ← addConstant objects ``Quot quotConst
  let objects ← addConstant objects ``Quot.mk quotMkConst
  let objects ← addConstant objects ``Quot.lift quotLiftConst
  let objects ← addConstant objects ``Quot.ind quotIndConst
  return .defeq quotDefEq :: objects

theorem addQuotient_correct (objects : List VObject) :
    (addQuotient objects).map environment = (environment objects).addQuot := by
  unfold addQuotient VEnv.addQuot
  rw [← addConstant_correct]
  cases h₁ : addConstant objects ``Quot quotConst with
  | none => simp
  | some os₁ =>
    dsimp
    rw [← addConstant_correct]
    cases h₂ : addConstant os₁ ``Quot.mk quotMkConst with
    | none => simp
    | some os₂ =>
      dsimp
      rw [← addConstant_correct]
      cases h₃ : addConstant os₂ ``Quot.lift quotLiftConst with
      | none => simp
      | some os₃ =>
        dsimp
        rw [← addConstant_correct]
        cases h₄ : addConstant os₃ ``Quot.ind quotIndConst with
        | none => simp
        | some os₄ => simp [equation_environment]

/-- Apply only the finite-data update for a supported declaration. Header/body checking occurs
separately; general inductive and mutual-definition updates are rejected. -/
def update (objects : List VObject) : VDecl → Option (List VObject)
  | .axiom ci => addConstant objects ci.name ci.toVConstant
  | .def ci => (addConstant objects ci.name ci.toVConstant).map (.defeq ci.toDefEq :: ·)
  | .opaque ci => addConstant objects ci.name ci.toVConstant
  | .example _ => some objects
  | .quot => addQuotient objects
  | .induct _ | .mutualDef _ => none

theorem realize_step {objects : List VObject} {d : VDecl} {env' : VEnv}
    (h : SafeAdmission.Step (environment objects) d env') :
    ∃ objects', update objects d = some objects' ∧ environment objects' = env' := by
  cases h with
  | admitAxiom _ _ added => exact addConstant_realize added
  | @definition middle ci _ _ added =>
    obtain ⟨os, hos, henv⟩ := addConstant_realize added
    exact ⟨.defeq ci.toDefEq :: os, by simp [update, hos], by rw [equation_environment, henv]⟩
  | admitOpaque _ _ added => exact addConstant_realize added
  | checkExample => exact ⟨objects, rfl, rfl⟩
  | quotient _ added =>
    rw [← addQuotient_correct] at added
    exact Option.map_eq_some_iff.mp added

end VibeMath.Research.FiniteAdmission
