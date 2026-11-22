import Research.SafeAdmission
import Research.FiniteUpdates
import Research.InductiveAdmissionChecker
import Research.NormalizedInductiveChecker
import Research.ConvertedInductiveChecker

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

/-- Apply the schema-only finite-data update. Header/body checking occurs separately;
normalized and converted inductives use `certifiedUpdate`. Mutual definitions are rejected. -/
def update (objects : List VObject) : VDecl → Option (List VObject)
  | .axiom ci => addConstant objects ci.name ci.toVConstant
  | .def ci => (addConstant objects ci.name ci.toVConstant).map (.defeq ci.toDefEq :: ·)
  | .opaque ci => addConstant objects ci.name ci.toVConstant
  | .example _ => some objects
  | .quot => addQuotient objects
  | .induct d => InductiveAdmissionChecker.admit objects d
  | .mutualDef _ => none

/-- The earlier normalized-only encoding, retained for the explicit compatibility theorem.
Zero selects the schema catalog and a positive code carries normalized proof data. -/
def normalizedUpdate (objects : List VObject) (d : VDecl) (code : Nat) : Option (List VObject) :=
  match d with
  | .induct src => if code = 0 then update objects d else NormalizedInductiveAdmission.admit objects src (code - 1)
  | _ => update objects d

/-- Code zero selects schemas; odd codes select normalized certificates; positive
even codes select complete converted-source certificates. -/
def certifiedUpdate (objects : List VObject) (d : VDecl) (code : Nat) : Option (List VObject) :=
  match d with
  | .induct src =>
    if code = 0 then update objects d
    else if code % 2 = 1 then NormalizedInductiveAdmission.admit objects src (code / 2)
    else ConvertedInductiveAdmission.admit objects src (code / 2 - 1)
  | _ => update objects d

@[simp] theorem certifiedUpdate_normalized (objects : List VObject) (d : VInductDecl) (code : Nat) :
    certifiedUpdate objects (.induct d) (2 * code + 1) = NormalizedInductiveAdmission.admit objects d code := by
  have hd : (2 * code + 1) / 2 = code := by omega
  simp [certifiedUpdate, Nat.add_mod, hd]

@[simp] theorem certifiedUpdate_converted (objects : List VObject) (d : VInductDecl) (code : Nat) :
    certifiedUpdate objects (.induct d) (2 * code + 2) = ConvertedInductiveAdmission.admit objects d code := by
  have hd : (2 * code + 2) / 2 = code + 1 := by omega
  simp [certifiedUpdate, hd]

/-- Every earlier positive normalized update has an explicit certificate transport. -/
theorem normalizedUpdate_compat (objects : List VObject) (d : VDecl) (code : Nat) :
    certifiedUpdate objects d (2 * code + 1) = normalizedUpdate objects d (code + 1) := by
  cases d with
  | induct d => simp [normalizedUpdate]
  | _ => rfl

@[simp] theorem certifiedUpdate_zero (objects : List VObject) (d : VDecl) :
    certifiedUpdate objects d 0 = update objects d := by
  cases d <;> rfl

theorem realize_step {objects : List VObject} {d : VDecl} {env' : VEnv}
    (h : SafeAdmission.Step (environment objects) d env') :
    ∃ code objects', certifiedUpdate objects d code = some objects' ∧ environment objects' = env' := by
  cases h with
  | admitAxiom _ _ added => exact ⟨0, addConstant_realize added⟩
  | @definition middle ci _ _ added =>
    obtain ⟨os, hos, henv⟩ := addConstant_realize added
    exact ⟨0, .defeq ci.toDefEq :: os, by simp [update, hos], by rw [equation_environment, henv]⟩
  | admitOpaque _ _ added => exact ⟨0, addConstant_realize added⟩
  | checkExample => exact ⟨0, objects, rfl, rfl⟩
  | @wrapper _ n added =>
    rw [← WrapperAdmission.addFinite_correct] at added
    obtain ⟨os, hos, he⟩ := Option.map_eq_some_iff.mp added
    refine ⟨0, os, ?_, he⟩
    rw [certifiedUpdate_zero]
    change InductiveAdmissionChecker.admit objects
      (InductiveAdmissionChecker.declaration (.inl n)) = some os
    simpa [InductiveAdmissionChecker.addFinite] using hos
  | @unary _ n added =>
    rw [← UnaryInductiveAdmission.addFinite_correct] at added
    obtain ⟨os, hos, he⟩ := Option.map_eq_some_iff.mp added
    refine ⟨0, os, ?_, he⟩
    rw [certifiedUpdate_zero]
    change InductiveAdmissionChecker.admit objects
      (InductiveAdmissionChecker.declaration (.inr (.inl n))) = some os
    simpa [InductiveAdmissionChecker.addFinite] using hos
  | @polynomial _ n added =>
    rw [← PolynomialAdmission.addFinite_correct] at added
    obtain ⟨os, hos, he⟩ := Option.map_eq_some_iff.mp added
    refine ⟨0, os, ?_, he⟩
    rw [certifiedUpdate_zero]
    change InductiveAdmissionChecker.admit objects
      (InductiveAdmissionChecker.declaration (.inr (.inr n))) = some os
    simpa [InductiveAdmissionChecker.addFinite] using hos
  | quotient _ added =>
    rw [← addQuotient_correct] at added
    exact ⟨0, Option.map_eq_some_iff.mp added⟩

  | normalized h =>
    obtain ⟨code, os, ha, he⟩ := NormalizedInductiveAdmission.admit_complete h
    exact ⟨2 * code + 1, os, by simpa only [certifiedUpdate_normalized] using ha, he⟩
  | converted h =>
    obtain ⟨code, os, ha, he⟩ := ConvertedInductiveAdmission.admit_complete h
    exact ⟨2 * code + 2, os, by simpa only [certifiedUpdate_converted] using ha, he⟩

end VibeMath.Research.FiniteAdmission
