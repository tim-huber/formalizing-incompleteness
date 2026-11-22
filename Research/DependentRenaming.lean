import Research.EnvironmentRenaming
import Research.FreshParameters
import Research.RecursiveArguments

/-! Uniform global-name renaming through dependent telescope and argument operations. -/

open Lean4Lean

namespace VibeMath.Research.DependentRenaming

open ConstantRenaming DependentTelescope

variable (ρ : Lean.Name → Lean.Name)

theorem context (Γ ds : List VExpr) :
    (DependentTelescope.context Γ ds).map (expr ρ) =
      DependentTelescope.context (Γ.map (expr ρ)) (ds.map (expr ρ)) := by
  induction ds generalizing Γ <;> simp only [DependentTelescope.context, List.map_nil, List.map_cons, *]

theorem foralls (ds : List VExpr) (B : VExpr) :
    expr ρ (DependentTelescope.foralls ds B) =
      DependentTelescope.foralls (ds.map (expr ρ)) (expr ρ B) := by
  induction ds <;> simp only [DependentTelescope.foralls, expr, List.map_nil, List.map_cons, *]

theorem lambdas (ds : List VExpr) (b : VExpr) :
    expr ρ (DependentTelescope.lambdas ds b) =
      DependentTelescope.lambdas (ds.map (expr ρ)) (expr ρ b) := by
  induction ds <;> simp only [DependentTelescope.lambdas, expr, List.map_nil, List.map_cons, *]

theorem apply (f : VExpr) (args : List VExpr) :
    expr ρ (DependentArguments.apply f args) =
      DependentArguments.apply (expr ρ f) (args.map (expr ρ)) := by
  induction args generalizing f <;> simp only [DependentArguments.apply, expr, List.map_nil, List.map_cons, *]

theorem applyFresh (ds : List VExpr) (f : VExpr) :
    expr ρ (DependentTelescope.applyFresh ds f) =
      DependentTelescope.applyFresh (ds.map (expr ρ)) (expr ρ f) := by
  induction ds generalizing f <;> simp only [DependentTelescope.applyFresh, expr, VExpr.lift,
    ConstantRenaming.liftN, List.map_nil, List.map_cons, *]

theorem lift (ds : List VExpr) (n k : Nat) :
    (DependentTelescope.lift n k ds).map (expr ρ) =
      DependentTelescope.lift n k (ds.map (expr ρ)) := by
  induction ds generalizing k <;> simp only [DependentTelescope.lift,
    ConstantRenaming.liftN, List.map_nil, List.map_cons, *]

theorem instantiate (ds : List VExpr) (a : VExpr) (k : Nat) :
    (DependentTelescope.instantiate a k ds).map (expr ρ) =
      DependentTelescope.instantiate (expr ρ a) k (ds.map (expr ρ)) := by
  induction ds generalizing k <;> simp only [DependentTelescope.instantiate,
    ConstantRenaming.inst, List.map_nil, List.map_cons, *]

theorem arguments_instantiate (args : List VExpr) (B : VExpr) :
    expr ρ (DependentArguments.instantiate args B) =
      DependentArguments.instantiate (args.map (expr ρ)) (expr ρ B) := by
  induction args generalizing B <;> simp only [DependentArguments.instantiate,
    ConstantRenaming.inst, List.map_nil, List.map_cons, List.length_map, *]

theorem freshVariables (n : Nat) :
    (DependentTelescope.freshVariables n).map (expr ρ) = DependentTelescope.freshVariables n := by
  induction n <;> simp only [DependentTelescope.freshVariables, List.map_nil, List.map_cons, expr, *]

theorem motiveType (ds : List VExpr) (f : VExpr) (v : VLevel) :
    expr ρ (DependentArguments.motiveType ds f v) =
      DependentArguments.motiveType (ds.map (expr ρ)) (expr ρ f) v := by
  simp only [DependentArguments.motiveType, foralls, expr, applyFresh]

theorem recursorType (ds : List VExpr) (f m : VExpr) :
    expr ρ (DependentArguments.recursorType ds f m) =
      DependentArguments.recursorType (ds.map (expr ρ)) (expr ρ f) (expr ρ m) := by
  simp only [DependentArguments.recursorType, DependentArguments.fiberArrow, foralls,
    expr, applyFresh, VExpr.lift, ConstantRenaming.liftN]

theorem typed {source target : VEnv} (hm : Maps ρ source target) {U : Nat} {Γ ds args : List VExpr}
    (h : DependentArguments.Typed source U Γ ds args) :
    DependentArguments.Typed target U (Γ.map (expr ρ)) (ds.map (expr ρ)) (args.map (expr ρ)) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    apply DependentArguments.Typed.cons (typing ρ hm ha)
    simpa only [instantiate] using ih

end VibeMath.Research.DependentRenaming
