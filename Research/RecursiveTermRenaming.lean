import Research.RecursiveParserRenaming
import Research.DependentConstructorPlans

/-! Renaming the parsed recursive data renames every generated hypothesis,
recursive call, minor premise, and complete computation body.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveRenaming

open ConstantRenaming RecursiveArguments DependentMinors

/-- Rename the selected family, motive, recursor, field, and recursive descriptor together. -/
def call (ρ : Lean.Name → Lean.Name) (c : Call) : Call :=
  ⟨argument ρ c.argument, expr ρ c.family, expr ρ c.motive, expr ρ c.recursor, expr ρ c.field⟩

/-- Rename the complete parsed constructor plan without changing field or call order. -/
def plan (ρ : Lean.Name → Lean.Name) (p : Plan) : Plan :=
  ⟨p.domains.map (expr ρ), p.resultIndices.map (expr ρ), p.calls.map (call ρ)⟩

/-- Rename both computation sides and their common type. -/
def body (ρ : Lean.Name → Lean.Name) (b : GeneratedEquations.Body) : GeneratedEquations.Body :=
  ⟨expr ρ b.lhs, expr ρ b.rhs, expr ρ b.type⟩

variable (ρ : Lean.Name → Lean.Name)

theorem family_expr (f : RecursiveFieldParser.Family) :
    expr ρ f.expr = (family ρ f).expr := by
  simp only [RecursiveFieldParser.Family.expr, DependentRenaming.apply, expr, family]

theorem spine_expr (s : RecursiveFieldParser.Spine) :
    expr ρ s.expr = (spine ρ s).expr := by
  simp only [RecursiveFieldParser.Spine.expr, DependentRenaming.apply, expr, spine]

theorem argument_lift (a : Argument) (n k : Nat) :
    argument ρ (a.lift n k) = (argument ρ a).lift n k := by
  simp only [argument, Argument.lift, DependentRenaming.lift, List.length_map,
    List.map_map, Function.comp_def, ConstantRenaming.liftN]

theorem argument_at (a : Argument) (f : VExpr) : expr ρ (a.at f) = (argument ρ a).at (expr ρ f) := by
  simp only [Argument.at, argument, DependentRenaming.apply, ConstantRenaming.liftN, List.length_map]

theorem argument_type (a : Argument) (f : VExpr) :
    expr ρ (a.type f) = (argument ρ a).type (expr ρ f) := by
  simp only [Argument.type, DependentRenaming.foralls, argument_at, argument]

theorem argument_hypothesis (a : Argument) (m f : VExpr) :
    expr ρ (a.hypothesis m f) = (argument ρ a).hypothesis (expr ρ m) (expr ρ f) := by
  simp only [Argument.hypothesis, DependentRenaming.foralls, expr, argument_at, DependentRenaming.applyFresh, argument]

theorem argument_call (a : Argument) (recFn f : VExpr) :
    expr ρ (a.recursiveCall recFn f) = (argument ρ a).recursiveCall (expr ρ recFn) (expr ρ f) := by
  simp only [Argument.recursiveCall, DependentRenaming.lambdas, expr, argument_at, DependentRenaming.applyFresh, argument]

theorem call_hypothesis (c : Call) : expr ρ c.hypothesis = (call ρ c).hypothesis := argument_hypothesis ..
theorem call_value (c : Call) : expr ρ c.value = (call ρ c).value := argument_call ..

theorem hypotheses (hs : List VExpr) (B : VExpr) :
    expr ρ (DependentMinors.hypotheses hs B) = DependentMinors.hypotheses (hs.map (expr ρ)) (expr ρ B) := by
  induction hs <;> simp only [DependentMinors.hypotheses, List.map_nil, List.map_cons,
    expr, VExpr.lift, ConstantRenaming.liftN, *]

theorem plan_family (p : Plan) (f : VExpr) : expr ρ (p.familyAt f) = (plan ρ p).familyAt (expr ρ f) := by
  simp only [Plan.familyAt, plan, DependentRenaming.apply, ConstantRenaming.liftN, List.length_map]

theorem plan_result (p : Plan) (m c : VExpr) :
    expr ρ (p.result m c) = (plan ρ p).result (expr ρ m) (expr ρ c) := by
  simp only [Plan.result, expr, plan_family, DependentRenaming.applyFresh, plan]

theorem plan_minor (p : Plan) (m c : VExpr) :
    expr ρ (p.minorType m c) = (plan ρ p).minorType (expr ρ m) (expr ρ c) := by
  simp only [Plan.minorType, DependentRenaming.foralls, hypotheses, plan_result,
    List.map_map, Function.comp_def, call_hypothesis, plan]

theorem plan_equation (p : Plan) (m c branch recFn : VExpr) :
    body ρ (p.equation m c branch recFn) =
      (plan ρ p).equation (expr ρ m) (expr ρ c) (expr ρ branch) (expr ρ recFn) := by
  simp only [Plan.equation, body, DependentRenaming.lambdas, DependentRenaming.foralls,
    DependentRenaming.apply, DependentRenaming.applyFresh, expr, plan_family, plan_result,
    List.map_map, Function.comp_def, call_value, plan]

end VibeMath.Research.RecursiveRenaming
