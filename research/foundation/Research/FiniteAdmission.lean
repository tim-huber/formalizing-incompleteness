import Research.SafeAdmission
import Research.FiniteUpdates
import Research.InductiveAdmissionChecker

/-! Finite data updates corresponding exactly to safe declaration admission. -/

open Lean4Lean

namespace VibeMath.Research.FiniteAdmission

open FiniteCertificates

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
separately; only the two proved inductive schemas are supported; mutual definitions are rejected. -/
def update (objects : List VObject) : VDecl → Option (List VObject)
  | .axiom ci => addConstant objects ci.name ci.toVConstant
  | .def ci => (addConstant objects ci.name ci.toVConstant).map (.defeq ci.toDefEq :: ·)
  | .opaque ci => addConstant objects ci.name ci.toVConstant
  | .example _ => some objects
  | .quot => addQuotient objects
  | .induct d => InductiveAdmissionChecker.admit objects d
  | .mutualDef _ => none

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
  | @wrapper _ n added =>
    rw [← WrapperAdmission.addFinite_correct] at added
    obtain ⟨os, hos, he⟩ := Option.map_eq_some_iff.mp added
    refine ⟨os, ?_, he⟩
    change InductiveAdmissionChecker.admit objects
      (InductiveAdmissionChecker.declaration (.inl n)) = some os
    simpa [InductiveAdmissionChecker.addFinite] using hos
  | @unary _ n added =>
    rw [← UnaryInductiveAdmission.addFinite_correct] at added
    obtain ⟨os, hos, he⟩ := Option.map_eq_some_iff.mp added
    refine ⟨os, ?_, he⟩
    change InductiveAdmissionChecker.admit objects
      (InductiveAdmissionChecker.declaration (.inr n)) = some os
    simpa [InductiveAdmissionChecker.addFinite] using hos
  | quotient _ added =>
    rw [← addQuotient_correct] at added
    exact Option.map_eq_some_iff.mp added

end VibeMath.Research.FiniteAdmission
