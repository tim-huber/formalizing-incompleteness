import Research.PolynomialRecursors

/-! Capture-free weakening of generated polynomial recursor components.
These equalities let an earlier branch or recursor remain available as later
branches and constructor fields are bound. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialRecursors

open PolynomialConstructors

theorem hypotheses_lift (m target : VExpr) (tails : List VExpr) (n k : Nat) :
    (hypotheses m target tails).liftN n k =
      hypotheses (m.liftN n k) (target.liftN n k) (tails.map (·.liftN n k)) := by
  induction tails with
  | nil => rfl
  | cons t ts ih =>
    simp only [hypotheses, List.map_cons, VExpr.liftN, ← VExpr.lift_liftN', ih]

/-- Weakening commutes with binding constructor fields and collecting their
recursive induction hypotheses. -/
theorem minorAux_lift (name : Lean.Name) (u : VLevel) (fs : List Field)
    (A m ctor : VExpr) (tails : List VExpr) (n k : Nat) :
    (minorAux name u fs A m ctor tails).liftN n k =
      minorAux name u fs (A.liftN n k) (m.liftN n k) (ctor.liftN n k)
        (tails.map (·.liftN n k)) := by
  induction fs generalizing A m ctor tails k with
  | nil => exact hypotheses_lift m ctor tails n k
  | cons f fs ih =>
    cases f <;>
      simp only [minorAux, VExpr.liftN, field_lift, ih, ← VExpr.lift_liftN',
        liftVar_zero, List.map_map, List.map_append, List.map_cons, List.map_nil,
        Function.comp_def]

theorem minorType_lift (name : Lean.Name) (u : VLevel) (c : Constructor)
    (A m : VExpr) (n k : Nat) :
    (minorType name u c A m).liftN n k =
      minorType name u c (A.liftN n k) (m.liftN n k) := by
  simp only [minorType, minorAux_lift, VExpr.liftN, List.map_nil]

/-- Weakening the entire remaining branch telescope only weakens its parameter
and motive; bound branch names remain locally bound. -/
theorem recursorTail_lift (name : Lean.Name) (u : VLevel) (cs : List Constructor)
    (A m : VExpr) (n k : Nat) :
    (recursorTail name u cs A m).liftN n k =
      recursorTail name u cs (A.liftN n k) (m.liftN n k) := by
  induction cs generalizing A m k with
  | nil =>
    simp only [recursorTail, carrier, VExpr.liftN, ← VExpr.lift_liftN', liftVar_zero]
  | cons c cs ih =>
    simp only [recursorTail, VExpr.liftN, minorType_lift, ih, ← VExpr.lift_liftN']

end VibeMath.Research.PolynomialRecursors
