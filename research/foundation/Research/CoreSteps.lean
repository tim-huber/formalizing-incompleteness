import Research.LevelDecision
import Lean4Lean.Theory.Typing.Basic

/-!
# Finite data describing every core inference rule

Each step has a computable conclusion and zero to three premises. Its side
conditions are decidable whenever the environment's equation membership is
decidable. This is a certificate language for the existing judgment, not a
replacement definition of provability. `Rule.sound` proves that every accepted
local step is an actual Lean4Lean inference.
-/

open Lean4Lean

namespace VibeMath.Research.CoreSteps

deriving instance DecidableEq for VLevel
deriving instance DecidableEq for VExpr
deriving instance DecidableEq for VConstant
deriving instance DecidableEq for VDefEq

/-- Finite syntax for the core's typed definitional-equality judgment, including its local context
and universe bound. -/
structure Judgment where
  /-- Number of universe parameters available to the judgment. -/
  universes : Nat
  /-- Local variable types, ordered from newest binder to oldest. -/
  context : List VExpr
  /-- The left expression being compared. -/
  lhs : VExpr
  /-- The right expression being compared at the same type. -/
  rhs : VExpr
  /-- The common type at which the two expressions are definitionally equal. -/
  type : VExpr
  deriving DecidableEq

/-- Interpret the finite judgment data in Lean4Lean's existing `IsDefEq` relation. -/
def Judgment.Holds (env : VEnv) (j : Judgment) : Prop :=
  env.IsDefEq j.universes j.context j.lhs j.rhs j.type

/-- Look up a de Bruijn variable's type, lifting it through the binders crossed during lookup;
out-of-range indices return `none`. -/
def lookup : List VExpr → Nat → Option VExpr
  | [], _ => none
  | ty :: _, 0 => some ty.lift
  | _ :: rest, i + 1 => (lookup rest i).map VExpr.lift

theorem lookup_iff {Γ : List VExpr} {i : Nat} {ty : VExpr} :
    lookup Γ i = some ty ↔ Lookup Γ i ty := by
  induction Γ generalizing i ty with
  | nil => constructor <;> intro h <;> cases h
  | cons A Γ ih =>
    cases i with
    | zero =>
      constructor
      · intro h; cases h; exact .zero
      · intro h; cases h; rfl
    | succ i =>
      constructor
      · intro h
        obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .succ (ih.mp hB)
      · intro h
        cases h with
        | succ h => simp [lookup, ih.mpr h]

/-- Finite data for each primitive core inference rule; premises, conclusion, and side conditions
are defined separately. -/
inductive Rule where
  | bvar (index : Nat) (type : VExpr)
  | sort (left right : VLevel)
  | constant (name : Lean.Name) (info : VConstant) (left right : List VLevel)
  | symmetry (a b type : VExpr)
  | transitivity (a b c type : VExpr)
  | application (f f' a a' domain body : VExpr)
  | lambda (domain domain' body body' type : VExpr) (level : VLevel)
  | forallType (domain domain' body body' : VExpr) (domainLevel bodyLevel : VLevel)
  | conversion (oldType newType a b : VExpr) (level : VLevel)
  | beta (domain body bodyType argument : VExpr)
  | eta (f domain body : VExpr)
  | proofIrrelevance (proposition left right : VExpr)
  | equation (equation : VDefEq) (levels : List VLevel)
  deriving DecidableEq

/-- Compute the conclusion determined by a rule's expression data and ambient context. -/
def Rule.conclusion (U : Nat) (Γ : List VExpr) : Rule → Judgment
  | .bvar i ty => ⟨U, Γ, .bvar i, .bvar i, ty⟩
  | .sort u v => ⟨U, Γ, .sort u, .sort v, .sort (.succ u)⟩
  | .constant name ci us vs => ⟨U, Γ, .const name us, .const name vs, ci.type.instL us⟩
  | .symmetry a b ty => ⟨U, Γ, b, a, ty⟩
  | .transitivity a _ c ty => ⟨U, Γ, a, c, ty⟩
  | .application f f' a a' _ body => ⟨U, Γ, .app f a, .app f' a', body.inst a⟩
  | .lambda A A' b b' ty _ => ⟨U, Γ, .lam A b, .lam A' b', .forallE A ty⟩
  | .forallType A A' b b' u v => ⟨U, Γ, .forallE A b, .forallE A' b', .sort (.imax u v)⟩
  | .conversion _ B a b _ => ⟨U, Γ, a, b, B⟩
  | .beta A b B a => ⟨U, Γ, .app (.lam A b) a, b.inst a, B.inst a⟩
  | .eta f A B => ⟨U, Γ, .lam A (.app f.lift (.bvar 0)), f, .forallE A B⟩
  | .proofIrrelevance p h h' => ⟨U, Γ, h, h', p⟩
  | .equation df us => ⟨U, Γ, df.lhs.instL us, df.rhs.instL us, df.type.instL us⟩

/-- Compute the zero to three ordered premises required by a primitive inference rule. -/
def Rule.premises (U : Nat) (Γ : List VExpr) : Rule → List Judgment
  | .bvar .. | .sort .. | .constant .. | .equation .. => []
  | .symmetry a b ty => [⟨U, Γ, a, b, ty⟩]
  | .transitivity a b c ty => [⟨U, Γ, a, b, ty⟩, ⟨U, Γ, b, c, ty⟩]
  | .application f f' a a' A B => [⟨U, Γ, f, f', .forallE A B⟩, ⟨U, Γ, a, a', A⟩]
  | .lambda A A' b b' ty u => [⟨U, Γ, A, A', .sort u⟩, ⟨U, A :: Γ, b, b', ty⟩]
  | .forallType A A' b b' u v => [⟨U, Γ, A, A', .sort u⟩, ⟨U, A :: Γ, b, b', .sort v⟩]
  | .conversion A B a b u => [⟨U, Γ, A, B, .sort u⟩, ⟨U, Γ, a, b, A⟩]
  | .beta A b B a => [⟨U, A :: Γ, b, b, B⟩, ⟨U, Γ, a, a, A⟩]
  | .eta f A B => [⟨U, Γ, f, f, .forallE A B⟩]
  | .proofIrrelevance p h h' =>
    [⟨U, Γ, p, p, .sort .zero⟩, ⟨U, Γ, h, h, p⟩, ⟨U, Γ, h', h', p⟩]

/-- Check variable lookup, constant/equation membership, and universe constraints not represented as
typing premises. -/
def Rule.Conditions (env : VEnv) (U : Nat) (Γ : List VExpr) : Rule → Prop
  | .bvar i ty => lookup Γ i = some ty
  | .sort u v => u.WF U ∧ v.WF U ∧ u ≈ v
  | .constant name ci us vs =>
    env.constants name = some ci ∧ (∀ u ∈ us, u.WF U) ∧ (∀ v ∈ vs, v.WF U) ∧
      us.length = ci.uvars ∧ List.Forall₂ (· ≈ ·) us vs
  | .equation df us => env.defeqs df ∧ (∀ u ∈ us, u.WF U) ∧ us.length = df.uvars
  | _ => True

/-- Use the proved semantic universe-equivalence decision procedure for rule side conditions. -/
local instance decidableLevelEquiv : DecidableRel (fun u v : VLevel => u ≈ v) := LevelDecision.decideEquiv

instance Rule.decidableConditions (env : VEnv) [DecidablePred env.defeqs]
    (U : Nat) (Γ : List VExpr) (r : Rule) : Decidable (r.Conditions env U Γ) := by
  cases r <;> simp only [Rule.Conditions] <;> infer_instance

theorem Rule.sound {env : VEnv} {U : Nat} {Γ : List VExpr} (r : Rule)
    (conditions : r.Conditions env U Γ)
    (premises : ∀ j ∈ r.premises U Γ, j.Holds env) :
    (r.conclusion U Γ).Holds env := by
  cases r with
  | bvar i ty => exact .bvar (lookup_iff.mp conditions)
  | sort u v => exact .sortDF conditions.1 conditions.2.1 conditions.2.2
  | constant name ci us vs =>
    exact .constDF conditions.1 conditions.2.1 conditions.2.2.1
      conditions.2.2.2.1 conditions.2.2.2.2
  | symmetry a b ty => exact .symm (premises ⟨U, Γ, a, b, ty⟩ (by simp [Rule.premises]))
  | transitivity a b c ty =>
    exact .trans (premises ⟨U, Γ, a, b, ty⟩ (by simp [Rule.premises]))
      (premises ⟨U, Γ, b, c, ty⟩ (by simp [Rule.premises]))
  | application f f' a a' A B =>
    exact .appDF (premises ⟨U, Γ, f, f', .forallE A B⟩ (by simp [Rule.premises]))
      (premises ⟨U, Γ, a, a', A⟩ (by simp [Rule.premises]))
  | lambda A A' b b' ty u =>
    exact .lamDF (premises ⟨U, Γ, A, A', .sort u⟩ (by simp [Rule.premises]))
      (premises ⟨U, A :: Γ, b, b', ty⟩ (by simp [Rule.premises]))
  | forallType A A' b b' u v =>
    exact .forallEDF (premises ⟨U, Γ, A, A', .sort u⟩ (by simp [Rule.premises]))
      (premises ⟨U, A :: Γ, b, b', .sort v⟩ (by simp [Rule.premises]))
  | conversion A B a b u =>
    exact .defeqDF (premises ⟨U, Γ, A, B, .sort u⟩ (by simp [Rule.premises]))
      (premises ⟨U, Γ, a, b, A⟩ (by simp [Rule.premises]))
  | beta A b B a =>
    exact .beta (premises ⟨U, A :: Γ, b, b, B⟩ (by simp [Rule.premises]))
      (premises ⟨U, Γ, a, a, A⟩ (by simp [Rule.premises]))
  | eta f A B => exact .eta (premises ⟨U, Γ, f, f, .forallE A B⟩ (by simp [Rule.premises]))
  | proofIrrelevance p h h' =>
    exact .proofIrrel (premises ⟨U, Γ, p, p, .sort .zero⟩ (by simp [Rule.premises]))
      (premises ⟨U, Γ, h, h, p⟩ (by simp [Rule.premises]))
      (premises ⟨U, Γ, h', h', p⟩ (by simp [Rule.premises]))
  | equation df us => exact .extra conditions.1 conditions.2.1 conditions.2.2

#print axioms Rule.sound

end VibeMath.Research.CoreSteps
