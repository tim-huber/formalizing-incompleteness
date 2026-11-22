import Research.MutualMotiveLookups
import Research.DependentMinorIndependence

/-! Assemble all indexed mutual-recursion motives and minor premises into headers.
Input interfaces and normalized constructor bodies live after the shared
parameters. The generator parses every constructor, derives its minor premise,
and binds all minors before the target family's indices and major premise.
No arbitrary minor-header or recursor-header syntax is accepted as input.
Universe and elimination permission, normalization, and admission remain separate.
-/

open Lean4Lean

namespace VibeMath.Research.MutualHeaders

open DependentTelescope DependentArguments DependentMinors

/-- An indexed family interface in the context of shared parameters. -/
structure Indexed where
  /-- Declared family name. -/
  name : Lean.Name
  /-- Universe arguments of this declaration. -/
  levels : List VLevel
  /-- Actual shared parameter expressions. -/
  parameters : List VExpr
  /-- Dependent index telescope. -/
  indices : List VExpr
  /-- Family result universe. -/
  level : VLevel

/-- Parser interface under the generated motive binders. -/
def Indexed.signature (f : Indexed) (depth : Nat) : RecursiveFieldParser.Family :=
  ⟨f.name, f.levels, f.parameters.map (fun p => p.liftN depth), f.indices.length⟩

/-- Typed family interface used to generate its indexed motive. -/
def Indexed.family (f : Indexed) : MutualRecursors.Family :=
  ⟨f.name, f.indices, DependentArguments.apply (.const f.name f.levels) f.parameters, f.level⟩

theorem Indexed.signature_expr (f : Indexed) (depth : Nat) :
    (f.signature depth).expr = f.family.expr.liftN depth := by
  simp only [Indexed.signature, RecursiveFieldParser.Family.expr, Indexed.family,
    RecursiveFieldParser.apply_lift, VExpr.liftN]

/-- Constructor names and normalized types are source data; the family index fixes their target. -/
structure Constructor where
  /-- Position of the target family in declaration order. -/
  familyIndex : Nat
  /-- Actual constructor name. -/
  name : Lean.Name
  /-- Constructor type after shared parameters, before generated motives. -/
  type : VExpr

/-- Apply the actual constructor constant to its shared parameters. -/
def Constructor.term (c : Constructor) (f : Indexed) (depth : Nat) : VExpr :=
  DependentArguments.apply (.const c.name f.levels) (f.parameters.map (fun p => p.liftN depth))

theorem Constructor.term_lift (c : Constructor) (f : Indexed) (depth : Nat) :
    c.term f depth = (c.term f 0).liftN depth := by
  simp [Constructor.term, RecursiveFieldParser.apply_lift, VExpr.liftN]

/-- Generate all family motives before any constructor minor premise. -/
def motiveDomains (fs : List Indexed) (v : VLevel) : List VExpr :=
  MutualRecursors.motives v (fs.map Indexed.family) 0

/-- The finite table refers to exactly the newly bound motive variables. -/
def table (fs : List Indexed) : FiniteConstructorPlans.Table :=
  MutualRecursors.motiveTable (fs.map Indexed.family)

/-- Parse a constructor under all motives; recursor slots are unused in minor types. -/
def planFor (fs : List Indexed) (c : Constructor) (f : Indexed) : Option Plan :=
  FiniteConstructorPlans.generate (table fs) (fs.map Indexed.name)
    (fs.map fun g => g.signature fs.length) (f.signature fs.length) (c.type.liftN fs.length)

/-- Generate the minor premise from the selected family and actual constructor syntax. -/
def minor (fs : List Indexed) (c : Constructor) : Option VExpr := do
  let f ← fs[c.familyIndex]?
  let p ← planFor fs c f
  pure (p.minorType (FiniteConstructorPlans.motive (table fs) f.name) (c.term f fs.length))

/-- Generate all constructor minor types in their common parameter-and-motive context. -/
def minors (fs : List Indexed) : List Constructor → Option (List VExpr)
  | [] => some []
  | c :: cs => do
    let A ← minor fs c
    let rest ← minors fs cs
    pure (A :: rest)

/-- Indices and major premise of one selected recursor, after the shared motive context. -/
def resultType (fs : List Indexed) (f : Indexed) : VExpr :=
  recursorType (DependentTelescope.lift fs.length 0 f.indices) (f.signature fs.length).expr
    (FiniteConstructorPlans.motive (table fs) f.name)

/-- Bind every motive, then every automatically generated minor premise. -/
def header (fs : List Indexed) (v : VLevel) (f : Indexed) (types : List VExpr) : VExpr :=
  foralls (motiveDomains fs v) (hypotheses types (resultType fs f))

/-- Generate a target recursor header from the full finite mutual block. -/
def generate (fs : List Indexed) (v : VLevel) (cs : List Constructor) (targetIndex : Nat) : Option VExpr := do
  let f ← fs[targetIndex]?
  let types ← minors fs cs
  pure (header fs v f types)

theorem motiveDomains_length (fs : List Indexed) (v : VLevel) :
    (motiveDomains fs v).length = fs.length := by
  simp only [motiveDomains, MutualRecursors.motives_length, List.length_map]

/-- Each input constructor contributes exactly one generated minor premise. -/
theorem minors_length {fs : List Indexed} {cs : List Constructor} {types : List VExpr}
    (h : minors fs cs = some types) : types.length = cs.length := by
  induction cs generalizing types with
  | nil => cases h; rfl
  | cons c cs ih =>
    obtain ⟨A, _, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, heq⟩ := Option.bind_eq_some_iff.mp htail
    cases heq
    exact congrArg Nat.succ (ih hrest)

end VibeMath.Research.MutualHeaders
