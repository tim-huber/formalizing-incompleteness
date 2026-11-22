import Research.DependentMinors
import Research.RecursiveArgumentLifting

/-! Weakening the complete dependent minor and computation-body generators. -/

open Lean4Lean

namespace VibeMath.Research.DependentMinors

open DependentTelescope RecursiveArguments RecursiveFieldParser

theorem hypotheses_lift (types : List VExpr) (result : VExpr) (n k : Nat) :
    (hypotheses types result).liftN n k =
      hypotheses (types.map fun A => A.liftN n k) (result.liftN n k) := by
  induction types with
  | nil => rfl
  | cons A types ih =>
    simp only [hypotheses, List.map_cons, VExpr.liftN, ← VExpr.lift_liftN', ih]

/-- Weaken all call data in its surrounding constructor-field context. -/
def Call.lift (c : Call) (n k : Nat) : Call :=
  ⟨c.argument.lift n k, c.family.liftN n k, c.motive.liftN n k,
    c.recursor.liftN n k, c.field.liftN n k⟩

theorem Call.hypothesis_lift (c : Call) (n k : Nat) :
    (c.lift n k).hypothesis = c.hypothesis.liftN n k :=
  (Argument.hypothesis_lift ..).symm

theorem Call.value_lift (c : Call) (n k : Nat) :
    (c.lift n k).value = c.value.liftN n k :=
  (Argument.recursiveCall_lift ..).symm

/-- Weaken the fields and then shift the result and calls beneath every field binder. -/
def Plan.lift (p : Plan) (n k : Nat) : Plan :=
  ⟨DependentTelescope.lift n k p.domains,
    p.resultIndices.map (fun i => i.liftN n (k + p.domains.length)),
    p.calls.map (fun c => c.lift n (k + p.domains.length))⟩

theorem Plan.familyAt_lift (p : Plan) (f : VExpr) (n k : Nat) :
    (p.familyAt f).liftN n (k + p.domains.length) =
      (p.lift n k).familyAt (f.liftN n k) := by
  simp only [Plan.familyAt, Plan.lift, DependentTelescope.lift_length, apply_lift]
  rw [VExpr.liftN'_comm f n p.domains.length k 0 (Nat.zero_le k)]
  simp only [Nat.add_comm]

theorem Plan.result_lift (p : Plan) (m ctor : VExpr) (n k : Nat) :
    (p.result m ctor).liftN n (k + p.domains.length) =
      (p.lift n k).result (m.liftN n k) (ctor.liftN n k) := by
  simp only [Plan.result, VExpr.liftN, Plan.familyAt_lift, applyFresh_lift]
  rw [applyFresh_length p.domains (p.lift n k).domains _
    (DependentTelescope.lift_length n k p.domains).symm]

theorem Plan.minorType_lift (p : Plan) (m ctor : VExpr) (n k : Nat) :
    (p.minorType m ctor).liftN n k =
      (p.lift n k).minorType (m.liftN n k) (ctor.liftN n k) := by
  simp only [Plan.minorType, foralls_lift, hypotheses_lift, Plan.result_lift,
    Plan.lift, List.map_map, Function.comp_def, Call.hypothesis_lift]

/-- Every component of the generated equation commutes with capture-aware weakening. -/
theorem Plan.equation_lift (p : Plan) (m ctor branch rec : VExpr) (n k : Nat) :
    (p.lift n k).equation (m.liftN n k) (ctor.liftN n k) (branch.liftN n k) (rec.liftN n k) =
      ⟨(p.equation m ctor branch rec).lhs.liftN n k,
        (p.equation m ctor branch rec).rhs.liftN n k,
        (p.equation m ctor branch rec).type.liftN n k⟩ := by
  simp only [Plan.equation, lambdas_lift, foralls_lift, VExpr.liftN,
    Plan.familyAt_lift, Plan.result_lift, apply_lift, applyFresh_lift]
  rw [applyFresh_length p.domains (p.lift n k).domains (ctor.liftN n k)
    (DependentTelescope.lift_length n k p.domains).symm,
    applyFresh_length p.domains (p.lift n k).domains (branch.liftN n k)
    (DependentTelescope.lift_length n k p.domains).symm]
  simp only [Plan.lift, List.map_map, Function.comp_def, Call.value_lift]

end VibeMath.Research.DependentMinors
