import Research.RecursiveFieldParser

/-! Move extracted recursive fields beneath the remaining constructor fields. -/

open Lean4Lean

namespace VibeMath.Research.RecursiveArguments

open DependentTelescope RecursiveFieldParser

/-- Insert new surrounding variables, respecting each dependent function binder. -/
def Argument.lift (a : Argument) (n k : Nat) : Argument :=
  ⟨DependentTelescope.lift n k a.domains,
    a.indices.map fun i => i.liftN n (k + a.domains.length)⟩

theorem Argument.at_lift (a : Argument) (f : VExpr) (n k : Nat) :
    (a.at f).liftN n (k + a.domains.length) = (a.lift n k).at (f.liftN n k) := by
  simp only [Argument.at, Argument.lift, DependentTelescope.lift_length, apply_lift]
  rw [VExpr.liftN'_comm f n a.domains.length k 0 (Nat.zero_le k)]
  simp only [Nat.add_comm]

/-- A lifted extracted descriptor still reconstructs exactly the lifted source field. -/
theorem Argument.type_lift (a : Argument) (f : VExpr) (n k : Nat) :
    (a.type f).liftN n k = (a.lift n k).type (f.liftN n k) := by
  simp only [Argument.type, foralls_lift, Argument.at_lift]
  rfl

theorem Argument.hypothesis_lift (a : Argument) (m field : VExpr) (n k : Nat) :
    (a.hypothesis m field).liftN n k =
      (a.lift n k).hypothesis (m.liftN n k) (field.liftN n k) := by
  simp only [Argument.hypothesis, foralls_lift, VExpr.liftN, Argument.at_lift, applyFresh_lift]
  rw [applyFresh_length a.domains (a.lift n k).domains _
    (DependentTelescope.lift_length n k a.domains).symm]
  rfl

theorem Argument.recursiveCall_lift (a : Argument) (recFn field : VExpr) (n k : Nat) :
    (a.recursiveCall recFn field).liftN n k =
      (a.lift n k).recursiveCall (recFn.liftN n k) (field.liftN n k) := by
  simp only [Argument.recursiveCall, lambdas_lift, VExpr.liftN, Argument.at_lift, applyFresh_lift]
  rw [applyFresh_length a.domains (a.lift n k).domains _
    (DependentTelescope.lift_length n k a.domains).symm]
  rfl

end VibeMath.Research.RecursiveArguments
