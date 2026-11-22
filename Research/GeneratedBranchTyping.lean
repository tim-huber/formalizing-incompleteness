import Research.DependentPlanLifting
import Research.DependentMinorIndependence
import Research.DependentConstructorTyping
import Research.MinorTelescopes

/-! Connect generated headers to generated computation equations.
The branch is an actual variable bound by the generated minor telescope.
Its required equation-side type is derived from parsing before and after
branch binding, even when the recursive functions are supplied only later.
-/

open Lean4Lean

namespace VibeMath.Research.DependentConstructorPlans

open DependentTelescope DependentArguments DependentMinors RecursiveFieldParser

/-- Later recursive functions preserve the lifted minor generated before branch binding. -/
theorem generated_minor_after_binding {names : List Lean.Name} {fs : List Family} {target : Family}
    {motive r₁ r₂ : Lean.Name → VExpr} {type m ctor : VExpr} {p₁ p₂ : Plan} (n : Nat)
    (h₁ : generate names fs target motive r₁ type = some p₁)
    (h₂ : generate names (fs.map fun f => f.lift n 0) (target.lift n 0)
      (fun name => (motive name).liftN n) r₂ (type.liftN n) = some p₂) :
    p₂.minorType (m.liftN n) (ctor.liftN n) = (p₁.minorType m ctor).liftN n := by
  have h := generated_minor_recursors names (fs.map fun f => f.lift n 0) (target.lift n 0)
    (fun name => (motive name).liftN n) r₂ (fun name => (r₁ name).liftN n)
    (type.liftN n) (m.liftN n) (ctor.liftN n)
  rw [generated_minor_lift, h₁, h₂] at h
  exact Option.some.inj h

/-- The actual bound branch has exactly the newly parsed equation plan's minor type.
No assumption about branch typing or generated minor equality is required. -/
theorem generated_branch_typed {env : VEnv} {U : Nat} (Γ first rest : List VExpr)
    {names : List Lean.Name} {fs : List Family} {target : Family}
    {motive r₁ r₂ : Lean.Name → VExpr} {type m ctor : VExpr} {p₁ p₂ : Plan}
    (h₁ : generate names fs target motive r₁ type = some p₁)
    (h₂ : generate names
      (fs.map fun f => f.lift (first ++ p₁.minorType m ctor :: rest).length 0)
      (target.lift (first ++ p₁.minorType m ctor :: rest).length 0)
      (fun name => (motive name).liftN (first ++ p₁.minorType m ctor :: rest).length) r₂
      (type.liftN (first ++ p₁.minorType m ctor :: rest).length) = some p₂) :
    env.HasType U (context Γ (MinorTelescopes.domains (first ++ p₁.minorType m ctor :: rest) 0))
      (.bvar rest.length)
      (p₂.minorType (m.liftN (first ++ p₁.minorType m ctor :: rest).length)
        (ctor.liftN (first ++ p₁.minorType m ctor :: rest).length)) := by
  rw [generated_minor_after_binding _ h₁ h₂]
  exact .bvar (MinorTelescopes.branch_lookup Γ first rest (p₁.minorType m ctor))

/-- Both equation sides are typed using the branch actually bound in the generated
header. Constructor typing is weakened from the original context; neither branch
typing nor typing of generated recursive calls or equation sides is assumed. -/
theorem bound_equation_typed {env : VEnv} {U : Nat} (Γ first rest : List VExpr)
    {names : List Lean.Name} {fs : List Family} {target : Family}
    {motive r₁ r₂ : Lean.Name → VExpr} {type ctor : VExpr} {p₁ p₂ : Plan}
    (h₁ : generate names fs target motive r₁ type = some p₁)
    (types : List VExpr) (ht : types = first ++ p₁.minorType (motive target.name) ctor :: rest)
    (h₂ : generate names (fs.map fun f => f.lift types.length 0) (target.lift types.length 0)
      (fun name => (motive name).liftN types.length) r₂ (type.liftN types.length) = some p₂)
    (henv : env.Ordered)
    (hΓ : OnCtx (context Γ (MinorTelescopes.domains types 0)) (env.IsType U))
    (hc : env.HasType U Γ ctor type) (indices : List VExpr)
    (hindices : Typed env U (context (context Γ (MinorTelescopes.domains types 0)) p₂.domains)
      (DependentTelescope.lift p₂.domains.length 0 indices) p₂.resultIndices)
    (hr : env.HasType U (context Γ (MinorTelescopes.domains types 0)) (r₂ target.name)
      (recursorType indices (target.expr.liftN types.length) ((motive target.name).liftN types.length)))
    (hi : ∀ c ∈ p₂.calls, CallInterface env U
      (context (context Γ (MinorTelescopes.domains types 0)) p₂.domains) c) :
    (p₂.equation ((motive target.name).liftN types.length) (ctor.liftN types.length)
      (.bvar rest.length) (r₂ target.name)).Typed env U (context Γ (MinorTelescopes.domains types 0)) := by
  have hctor : env.HasType U (context Γ (MinorTelescopes.domains types 0))
      (ctor.liftN types.length) (type.liftN types.length) := by
    simpa only [MinorTelescopes.domains_length] using weaken henv hc (MinorTelescopes.domains types 0)
  have hb : env.HasType U (context Γ (MinorTelescopes.domains types 0)) (.bvar rest.length)
      (p₂.minorType ((motive target.name).liftN types.length) (ctor.liftN types.length)) := by
    subst types
    exact generated_branch_typed Γ first rest h₁ h₂
  have hr' : env.HasType U (context Γ (MinorTelescopes.domains types 0)) (r₂ target.name)
      (recursorType indices (target.lift types.length 0).expr
        ((motive target.name).liftN types.length)) := by
    simpa only [Family.expr_lift] using hr
  exact generated_equation_typed h₂ henv hΓ hctor hindices hb hr' hi

end VibeMath.Research.DependentConstructorPlans
