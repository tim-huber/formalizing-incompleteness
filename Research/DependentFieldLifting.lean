import Research.RecursiveParserLifting
import Research.DependentConstructorPlans

/-! Weakening each classified constructor field at its own dependent cutoff. -/

open Lean4Lean

namespace VibeMath.Research

namespace DependentTelescope

theorem lift_comm (ds : List VExpr) (n₁ n₂ k₁ k₂ : Nat) (h : k₂ ≤ k₁) :
    lift n₂ k₂ (lift n₁ k₁ ds) = lift n₁ (n₂ + k₁) (lift n₂ k₂ ds) := by
  induction ds generalizing k₁ k₂ with
  | nil => rfl
  | cons A ds ih =>
    simp only [lift, VExpr.liftN'_comm A n₁ n₂ k₁ k₂ h]
    rw [ih (k₁ + 1) (k₂ + 1) (Nat.add_le_add_right h 1), Nat.add_assoc]

end DependentTelescope

namespace RecursiveArguments

theorem Argument.lift_comm (a : Argument) (n₁ n₂ k₁ k₂ : Nat) (h : k₂ ≤ k₁) :
    (a.lift n₁ k₁).lift n₂ k₂ = (a.lift n₂ k₂).lift n₁ (n₂ + k₁) := by
  simp only [Argument.lift, DependentTelescope.lift_length,
    DependentTelescope.lift_comm a.domains n₁ n₂ k₁ k₂ h, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  simpa only [Nat.add_assoc] using VExpr.liftN'_comm i n₁ n₂
    (k₁ + a.domains.length) (k₂ + a.domains.length) (Nat.add_le_add_right h _)

end RecursiveArguments

namespace DependentConstructorPlans

open RecursiveFieldParser RecursiveFieldSelection

theorem underField_lift (f : Family) (n k : Nat) :
    underField (f.lift n k) = (underField f).lift n (k + 1) := by
  simp only [underField, Family.lift, List.map_map, Function.comp_def, VExpr.lift_liftN']

/-- Weaken each classification under all earlier fields, preserving independent entries. -/
def liftSelections (n : Nat) : Nat → List (Option Selected) → List (Option Selected)
  | _, [] => []
  | k, s :: rest => s.map (fun s => s.lift n k) :: liftSelections n (k + 1) rest

theorem liftSelections_length (rs : List (Option Selected)) (n k : Nat) :
    (liftSelections n k rs).length = rs.length := by
  induction rs generalizing k <;> simp only [liftSelections, List.length_cons, List.length_nil, *]

/-- Complete field scanning, including failures, commutes with context insertion. -/
theorem fields_lift (names : List Lean.Name) (fs : List Family) (ds : List VExpr) (n k : Nat) :
    fields names (fs.map fun f => f.lift n k) (DependentTelescope.lift n k ds) =
      (fields names fs ds).map (liftSelections n k) := by
  induction ds generalizing fs k with
  | nil => rfl
  | cons A ds ih =>
    have hfs : (fs.map (fun f => f.lift n k)).map underField =
        (fs.map underField).map (fun f => f.lift n (k + 1)) := by
      simp only [List.map_map, Function.comp_def, underField_lift]
    simp only [DependentTelescope.lift, fields, classify_lift, hfs, ih]
    cases classify names fs A <;> cases fields names (fs.map underField) ds <;> rfl

end DependentConstructorPlans

end VibeMath.Research
