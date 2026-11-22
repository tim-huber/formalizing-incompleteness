import Research.MutualRecursorApplications
import Research.FiniteInterfaceBinding

/-! Generate all closed equations of a normalized indexed mutual block.
Inputs are source family/constructor data, recursor names and universe arguments,
and the shared parameter telescope. All motives, minors, recursive applications,
branch positions, and computation sides are computed. This is not an admission rule.
-/

open Lean4Lean

namespace VibeMath.Research.MutualEquations

open DependentTelescope DependentMinors MutualHeaders

/-- Each source family specifies the constant used for its generated recursor. -/
abbrev Entry := Indexed × Recursor

/-- Declaration-order family interfaces extracted from the finite source block. -/
def families (entries : List Entry) : List Indexed := entries.map Prod.fst

/-- Actual recursor applications to all shared parameters, motives, and minors. -/
def recursorTable (entries : List Entry) (v : VLevel) (types : List VExpr) : FiniteConstructorPlans.Table :=
  entries.map fun entry =>
    (entry.1.name, .sort .zero, recursorTerm (families entries) v types entry.1 entry.2)

/-- Complete finite interfaces in the context after all generated minor binders. -/
def interfaces (entries : List Entry) (v : VLevel) (types : List VExpr) : FiniteConstructorPlans.Table :=
  FiniteConstructorPlans.bindInterfaces (table (families entries)) types.length
    (recursorTable entries v types)

/-- Parse a constructor in the complete generated motive/minor context. -/
def plan (entries : List Entry) (v : VLevel) (types : List VExpr) (c : MutualHeaders.Constructor)
    (f : Indexed) : Option Plan :=
  let fs := families entries
  let depth := fs.length + types.length
  FiniteConstructorPlans.generate (interfaces entries v types) (fs.map Indexed.name)
    (fs.map fun g => g.signature depth) (f.signature depth) (c.type.liftN depth)

/-- Parse one constructor and use its actual branch variable and family's recursor. -/
def equation (entries : List Entry) (v : VLevel) (types : List VExpr) (c : MutualHeaders.Constructor)
    (branch : Nat) : Option GeneratedEquations.Body := do
  let fs := families entries
  let f ← fs[c.familyIndex]?
  let depth := fs.length + types.length
  let t := interfaces entries v types
  let p ← plan entries v types c f
  pure (p.equation (FiniteConstructorPlans.motive t f.name) (c.term f depth)
    (.bvar branch) (FiniteConstructorPlans.recursor t f.name))

/-- Assign branch variables in constructor order, counted from the last minor. -/
def bodies (entries : List Entry) (v : VLevel) (types : List VExpr) :
    List MutualHeaders.Constructor → Option (List GeneratedEquations.Body)
  | [] => some []
  | c :: cs => do
    let body ← equation entries v types c cs.length
    let rest ← bodies entries v types cs
    pure (body :: rest)

/-- Close a generated body over the shared parameters and generated motive/minor prefix. -/
def close (U : Nat) (domains : List VExpr) (body : GeneratedEquations.Body) : VDefEq :=
  ⟨U, lambdas domains body.lhs, lambdas domains body.rhs, foralls domains body.type⟩

/-- Generate every complete computation equation, deriving the header prefix from source data. -/
def generate (entries : List Entry) (v : VLevel) (cs : List MutualHeaders.Constructor)
    (parameters : List VExpr) (U : Nat) : Option (List VDefEq) := do
  let types ← minors (families entries) cs
  let bs ← bodies entries v types cs
  pure (bs.map (close U (parameters ++ prefixDomains (families entries) v types)))

theorem bodies_length {entries : List Entry} {v : VLevel} {types : List VExpr}
    {cs : List MutualHeaders.Constructor} {bs : List GeneratedEquations.Body}
    (h : bodies entries v types cs = some bs) : bs.length = cs.length := by
  induction cs generalizing bs with
  | nil => cases h; rfl
  | cons c cs ih =>
    obtain ⟨b, _, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, heq⟩ := Option.bind_eq_some_iff.mp htail
    cases heq
    exact congrArg Nat.succ (ih hrest)

/-- Every accepted source constructor produces exactly one complete computation equation. -/
theorem generate_length {entries : List Entry} {v : VLevel} {cs : List MutualHeaders.Constructor}
    {parameters : List VExpr} {U : Nat} {eqs : List VDefEq}
    (h : generate entries v cs parameters U = some eqs) : eqs.length = cs.length := by
  obtain ⟨types, _, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hbs, heq⟩ := Option.bind_eq_some_iff.mp htail
  cases heq
  simpa only [List.length_map] using bodies_length hbs

end VibeMath.Research.MutualEquations
