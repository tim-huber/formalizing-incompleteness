import Research.PolynomialAdmission
import Research.GeneratedPackageFinite
import Research.DeclarationEquality

/-! Exact recognition of arbitrary finite polynomial signatures. Parsing finds
only candidate parameter/direct-recursive fields; the final equality check
compares the complete input declaration, including every type and universe.
-/

open Lean4Lean

namespace VibeMath.Research.PolynomialAdmission

open PolynomialConstructors FiniteCertificates

/-- Parse a constructor telescope in the context of its already bound parameter. -/
def parseFields (name : Lean.Name) : VExpr → Nat → Option (List Field)
  | .forallE domain body, depth => do
    let field ← if domain = .bvar depth then some Field.parameter
      else if domain = carrier name (.param 0) (.bvar depth) then some Field.recursive
      else none
    let rest ← parseFields name body (depth + 1)
    return field :: rest
  | result, depth =>
    if result = carrier name (.param 0) (.bvar depth) then some [] else none

/-- The generated field telescope is recovered without any bounded-arity restriction. -/
theorem parseFields_telescope (name : Lean.Name) (fs : List Field) (depth : Nat) :
    parseFields name (telescope name (.param 0) fs (.bvar depth)) depth = some fs := by
  induction fs generalizing depth with
  | nil => simp [telescope, parseFields, carrier]
  | cons f fs ih =>
    cases f <;> simp [telescope, fieldType, parseFields, carrier, VExpr.lift, VExpr.liftN,
      liftVar, Nat.add_comm, ih]

/-- Extract a constructor candidate; whole-declaration comparison verifies its header. -/
def parseConstructor (name : Lean.Name) (c : VConstVal) : Option Constructor := do
  let .forallE _ body := c.type | none
  let fs ← parseFields name body 0
  return ⟨c.name, fs⟩

/-- Parse all constructor candidates in declaration order. -/
def parseConstructors (name : Lean.Name) : List VConstVal → Option (List Constructor)
  | [] => some []
  | c :: cs => do
    let head ← parseConstructor name c
    let tail ← parseConstructors name cs
    return head :: tail

theorem parseConstructors_generated (name : Lean.Name) (cs : List Constructor) :
    parseConstructors name (cs.map fun c =>
      ({ name := c.name, uvars := 1, type := (constructorHeader name c.fields).type } : VConstVal)) =
      some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [constructorHeader] at ih
    simp [parseConstructors, parseConstructor, constructorHeader, parseFields_telescope, ih]

/-- Parsing is followed by exact equality with the entire generated declaration. -/
def recognize (d : VInductDecl) : Option Schema := do
  let t ← d.types.head?
  let cs ← parseConstructors t.name t.ctors
  if d = declaration t.name cs then some ⟨t.name, cs⟩ else none

theorem recognize_declaration (s : Schema) :
    recognize (declaration s.typeName s.constructors) = some s := by
  cases s
  simp [recognize, declaration, parseConstructors_generated]

/-- Accepted input equals the full supported declaration, not merely a recognized prefix. -/
theorem recognize_sound {d : VInductDecl} {s : Schema} (h : recognize d = some s) :
    d = declaration s.typeName s.constructors := by
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; assumption
  · contradiction

/-- Execute the complete generated package against a finite environment. -/
def addFinite (objects : List VObject) (s : Schema) : Option (List VObject) :=
  GeneratedPackage.addFinite objects (package s.typeName s.constructors)

theorem addFinite_correct (objects : List VObject) (s : Schema) :
    (addFinite objects s).map environment = add (environment objects) s.typeName s.constructors :=
  GeneratedPackage.addFinite_correct objects (package s.typeName s.constructors)

/-- Recognize exactly, then generate and install every header and computation equation. -/
def admit (objects : List VObject) (d : VInductDecl) : Option (List VObject) := do
  let s ← recognize d
  addFinite objects s

theorem admit_sound {objects objects' : List VObject} {d : VInductDecl}
    (henv : (environment objects).Ordered) (h : admit objects d = some objects') :
    ∃ s : Schema, d = declaration s.typeName s.constructors ∧ (environment objects').Ordered ∧
      environment objects ≤ environment objects' := by
  obtain ⟨s, hs, added⟩ := Option.bind_eq_some_iff.mp h
  have ha : add (environment objects) s.typeName s.constructors = some (environment objects') := by
    rw [← addFinite_correct, added]
    rfl
  exact ⟨s, recognize_sound hs, ordered henv _ _ ha, monotone ha⟩

end VibeMath.Research.PolynomialAdmission
