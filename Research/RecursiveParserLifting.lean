import Research.RecursiveFieldSelection
import Research.RecursiveArgumentLifting

/-! Capture-aware weakening commutes with the normalized recursive-field parser.
The exact matching test is preserved in both directions, including rejection.
-/

open Lean4Lean

namespace VibeMath.Research

namespace StrictPositivity

theorem familyCheck_lift (names : List Lean.Name) (e : VExpr) (n k : Nat) :
    familyCheck names (e.liftN n k) = familyCheck names e := by
  induction e generalizing k <;> simp only [VExpr.liftN, familyCheck, free_lift, *]

theorem check_lift (names : List Lean.Name) (e : VExpr) (n k : Nat) :
    check names (e.liftN n k) = check names e := by
  induction e generalizing k <;>
    simp only [VExpr.liftN, check, free, familyCheck, free_lift, familyCheck_lift, *]

end StrictPositivity

namespace RecursiveFieldParser

/-- Weaken the ordinary arguments while keeping the constant head and universes. -/
def Spine.lift (s : Spine) (n k : Nat) : Spine :=
  { s with arguments := s.arguments.map fun a => a.liftN n k }

/-- Weaken under every dependent domain before reaching the final family application. -/
def View.lift (v : View) (n k : Nat) : View :=
  ⟨DependentTelescope.lift n k v.domains, v.target.lift n (k + v.domains.length)⟩

/-- Insert surrounding binders into the shared parameter expressions. -/
def Family.lift (f : Family) (n k : Nat) : Family :=
  { f with parameters := f.parameters.map fun a => a.liftN n k }

theorem Family.expr_lift (f : Family) (n k : Nat) :
    (f.lift n k).expr = f.expr.liftN n k := by
  simp only [Family.expr, Family.lift, apply_lift, VExpr.liftN]

theorem spine_lift (e : VExpr) (n k : Nat) :
    spine (e.liftN n k) = (spine e).map (fun s => s.lift n k) := by
  induction e generalizing k with
  | app f a ih _ =>
    simp only [VExpr.liftN, spine, ih, Option.map_map]
    congr 1
    funext s
    simp only [Function.comp_apply, Spine.lift, List.map_append, List.map_cons, List.map_nil]
  | bvar | sort | const | lam | forallE => rfl

theorem view_lift (e : VExpr) (n k : Nat) :
    view (e.liftN n k) = (view e).map (fun v => v.lift n k) := by
  induction e generalizing k with
  | forallE A B _ ih =>
    simp only [VExpr.liftN, view, ih, Option.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply, View.lift, DependentTelescope.lift, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]
  | app f a =>
    change (spine ((VExpr.app f a).liftN n k)).map (fun s => (⟨[], s⟩ : View)) = _
    rw [spine_lift]
    simp only [view, Option.map_map]
    rfl
  | bvar | sort | const | lam => rfl

theorem matchesFamily_lift (f : Family) (v : View) (n k : Nat) :
    matchesFamily (f.lift n k) (v.lift n k) = matchesFamily f v := by
  have hp : (f.parameters.map fun a => a.liftN n k).map
      (fun a => a.liftN v.domains.length) =
      (f.parameters.map fun a => a.liftN v.domains.length).map
        (fun a => a.liftN n (k + v.domains.length)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro a _
    simpa only [Function.comp_apply, Nat.add_comm] using
      VExpr.liftN'_comm a n v.domains.length k 0 (Nat.zero_le k)
  simp only [matchesFamily, Family.lift, View.lift, Spine.lift,
    DependentTelescope.lift_length, List.length_map, ← List.map_take, hp,
    List.map_inj_right (fun _ _ h => VExpr.liftN_inj.mp h)]

theorem argument_lift (f : Family) (v : View) (n k : Nat) :
    argument (f.lift n k) (v.lift n k) = (argument f v).lift n k := by
  simp only [argument, Family.lift, View.lift, Spine.lift, List.length_map,
    ← List.map_drop, RecursiveArguments.Argument.lift]

end RecursiveFieldParser

namespace RecursiveFieldSelection

open RecursiveFieldParser

/-- Move both the selected interface and its parsed recursive argument together. -/
def Selected.lift (s : Selected) (n k : Nat) : Selected :=
  ⟨s.family.lift n k, s.argument.lift n k⟩

theorem select_lift (fs : List Family) (v : View) (n k : Nat) :
    select (fs.map fun f => f.lift n k) (v.lift n k) =
      (select fs v).map (fun s => s.lift n k) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, select, matchesFamily_lift]
    split
    · simp only [argument_lift, Option.map_some, Selected.lift]
    · exact ih

theorem classify_lift (names : List Lean.Name) (fs : List Family) (e : VExpr) (n k : Nat) :
    classify names (fs.map fun f => f.lift n k) (e.liftN n k) =
      (classify names fs e).map (Option.map fun s => s.lift n k) := by
  simp only [classify, StrictPositivity.free_lift, StrictPositivity.check_lift]
  split
  · rfl
  · split
    · rw [view_lift]
      cases view e with
      | none => rfl
      | some v => simp only [Option.map_some, Option.bind_some, select_lift, Option.map_map]; rfl
    · rfl

end RecursiveFieldSelection

end VibeMath.Research
