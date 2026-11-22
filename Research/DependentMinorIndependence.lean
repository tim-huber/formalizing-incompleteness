import Research.DependentConstructorPlans

/-! Minor premises are generated before recursive functions are available.
Their syntax depends on the selected motives, fields, and indices, and is
provably independent of the recursor expressions later used in computation RHSs.
-/

open Lean4Lean

namespace VibeMath.Research.DependentConstructorPlans

open DependentMinors RecursiveFieldSelection RecursiveFieldParser

/-- Recursive-call expressions never occur in the generated induction-hypothesis types. -/
theorem hypotheses_recursors (motive r₁ r₂ : Lean.Name → VExpr) (total : Nat)
    (rs : List (Option Selected)) :
    (calls motive r₁ total rs).map Call.hypothesis = (calls motive r₂ total rs).map Call.hypothesis := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp only [calls, List.map_cons, makeCall, Call.hypothesis, ih]

/-- The complete parsed minor type is unchanged when recursive functions are supplied later.
This permits header construction without assuming those headers already exist. -/
theorem generated_minor_recursors (names : List Lean.Name) (fs : List Family) (target : Family)
    (motive r₁ r₂ : Lean.Name → VExpr) (type m ctor : VExpr) :
    (generate names fs target motive r₁ type).map (fun p => p.minorType m ctor) =
      (generate names fs target motive r₂ type).map (fun p => p.minorType m ctor) := by
  unfold generate
  cases hv : view type with
  | none => rfl
  | some v =>
    cases hm : matchesFamily target v with
    | false => simp [hm]
    | true =>
      cases hf : fields names fs v.domains with
      | none => simp [hm, hf]
      | some rs =>
        simp [hm, hf, Plan.minorType, Plan.result, Plan.familyAt,
          hypotheses_recursors motive r₁ r₂ v.domains.length rs]

end VibeMath.Research.DependentConstructorPlans
