import Research.DependentFieldLifting
import Research.DependentMinorLifting

/-! Complete parsed constructor plans commute with inserting surrounding binders.
This connects minor types generated before branch binding to equation plans
generated after all branches have been bound.
-/

open Lean4Lean

namespace VibeMath.Research.DependentConstructorPlans

open RecursiveFieldParser RecursiveFieldSelection RecursiveArguments DependentMinors

theorem makeCall_lift (motive recursor : Lean.Name → VExpr) (total remaining n base k : Nat)
    (s : Selected) (hk : k + (remaining + 1) = base + total) :
    makeCall (fun name => (motive name).liftN n base) (fun name => (recursor name).liftN n base)
      total remaining (s.lift n k) = (makeCall motive recursor total remaining s).lift n (base + total) := by
  have hc : remaining + 1 + k = base + total := by omega
  have hb : remaining < base + total := by omega
  simp only [makeCall, Selected.lift, Call.lift, Family.expr_lift,
    Argument.lift_comm s.argument n (remaining + 1) k 0 (Nat.zero_le k),
    VExpr.liftN'_comm s.family.expr n (remaining + 1) k 0 (Nat.zero_le k),
    VExpr.liftN'_comm (motive s.family.name) n total base 0 (Nat.zero_le base),
    VExpr.liftN'_comm (recursor s.family.name) n total base 0 (Nat.zero_le base),
    show (s.family.lift n k).name = s.family.name from rfl,
    hc, Nat.add_comm total base, VExpr.liftN, liftVar, hb, ite_true]

theorem calls_lift (motive recursor : Lean.Name → VExpr) (total n base k : Nat)
    (rs : List (Option Selected)) (hk : k + rs.length = base + total) :
    calls (fun name => (motive name).liftN n base) (fun name => (recursor name).liftN n base)
      total (liftSelections n k rs) =
      (calls motive recursor total rs).map (fun c => c.lift n (base + total)) := by
  induction rs generalizing k with
  | nil => rfl
  | cons s rs ih =>
    have ht : k + 1 + rs.length = base + total := by simp only [List.length_cons] at hk; omega
    cases s with
    | none => simp only [liftSelections, Option.map_none, calls]; exact ih (k + 1) ht
    | some s =>
      simp only [liftSelections, Option.map_some, calls, List.map_cons, liftSelections_length]
      rw [makeCall_lift motive recursor total rs.length n base k s hk, ih (k + 1) ht]

/-- The whole parser preserves exact plans when fresh surrounding variables are inserted. -/
theorem generate_lift (names : List Lean.Name) (fs : List Family) (target : Family)
    (motive recursor : Lean.Name → VExpr) (type : VExpr) (n k : Nat) :
    generate names (fs.map fun f => f.lift n k) (target.lift n k)
      (fun name => (motive name).liftN n k) (fun name => (recursor name).liftN n k)
      (type.liftN n k) = (generate names fs target motive recursor type).map (fun p => p.lift n k) := by
  unfold generate
  rw [view_lift]
  cases hv : view type with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, matchesFamily_lift]
    split
    · simp only [View.lift, fields_lift]
      cases hf : fields names fs v.domains with
      | none => rfl
      | some rs =>
        have hl := (fields_sound hf).length
        simp only [Option.map_some, Option.bind_some, Option.pure_def, Plan.lift,
          DependentTelescope.lift_length]
        rw [calls_lift motive recursor v.domains.length n k k rs (by rw [hl])]
        simp only [argument, Family.lift, Spine.lift, List.length_map, ← List.map_drop]
    · rfl

/-- In particular the generated branch type after inserting binders is exactly the lifted old type. -/
theorem generated_minor_lift (names : List Lean.Name) (fs : List Family) (target : Family)
    (motive recursor : Lean.Name → VExpr) (type m ctor : VExpr) (n k : Nat) :
    (generate names (fs.map fun f => f.lift n k) (target.lift n k)
      (fun name => (motive name).liftN n k) (fun name => (recursor name).liftN n k)
      (type.liftN n k)).map (fun p => p.minorType (m.liftN n k) (ctor.liftN n k)) =
      (generate names fs target motive recursor type).map (fun p => (p.minorType m ctor).liftN n k) := by
  rw [generate_lift]
  simp only [Option.map_map, Function.comp_def, Plan.minorType_lift]

end VibeMath.Research.DependentConstructorPlans
