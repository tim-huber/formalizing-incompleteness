import Lean4Lean.Theory.Typing.Lemmas

/-! Open equation bodies and typed lambda closure. A generator constructs both
sides and their common type before assigning the closed rule's universe count. -/

open Lean4Lean

namespace VibeMath.Research.GeneratedEquations

/-- Two expressions and their shared type, possibly in a nonempty local context. -/
structure Body where
  /-- The computation's unreduced expression. -/
  lhs : VExpr
  /-- The computation's specified result. -/
  rhs : VExpr
  /-- The common type of both sides. -/
  type : VExpr

/-- Both sides are checked in the same object environment, universes, and context. -/
def Body.Typed (env : VEnv) (U : Nat) (Γ : List VExpr) (body : Body) : Prop :=
  env.HasType U Γ body.lhs body.type ∧ env.HasType U Γ body.rhs body.type

/-- Close one local variable on both sides and in the shared type. -/
def Body.bind (A : VExpr) (body : Body) : Body :=
  ⟨.lam A body.lhs, .lam A body.rhs, .forallE A body.type⟩

/-- Lambda closure preserves the two typing derivations. -/
theorem Body.Typed.bind {env : VEnv} {U : Nat} {Γ : List VExpr} {body : Body}
    {A : VExpr} {u : VLevel} (ha : env.HasType U Γ A (.sort u))
    (h : body.Typed env U (A :: Γ)) : (body.bind A).Typed env U Γ :=
  ⟨VEnv.HasType.lam ha h.1, VEnv.HasType.lam ha h.2⟩

/-- Package a closed equation body as an object-environment computation rule. -/
def Body.close (U : Nat) (body : Body) : VDefEq := ⟨U, body.lhs, body.rhs, body.type⟩

/-- A closed pair of typing derivations is exactly the rule's well-formedness obligation. -/
theorem Body.Typed.close {env : VEnv} {U : Nat} {body : Body} (h : body.Typed env U []) :
    (body.close U).WF env := h

end VibeMath.Research.GeneratedEquations
