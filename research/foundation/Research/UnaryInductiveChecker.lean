import Research.UnaryInductiveAdmission
import Research.GeneratedPackageFinite
import Research.DeclarationEquality

/-! Exact recognition of the recursive unary schema. Candidate names come from
the input, but acceptance compares the entire declaration with the generated
schema. Extra types, constructors, parameters, universes, and altered types are
therefore rejected before any generated package is inserted. -/

open Lean4Lean

namespace VibeMath.Research.UnaryInductiveAdmission

open FiniteCertificates

/-- Extract candidate names, then compare the whole input with the exact schema. -/
def recognize (d : VInductDecl) : Option Names := do
  let t ← d.types.head?
  let z ← t.ctors[0]?
  let s ← t.ctors[1]?
  let n : Names := ⟨t.name, z.name, s.name⟩
  if d = declaration n then some n else none

theorem recognize_declaration (n : Names) : recognize (declaration n) = some n := by
  simp [recognize, declaration]

/-- Successful recognition supplies equality with the whole generated declaration. -/
theorem recognize_sound {d : VInductDecl} {n : Names} (h : recognize d = some n) :
    d = declaration n := by
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h; assumption
  · contradiction

/-- Generate all four headers and both recursive equations, rejecting collisions. -/
def addFinite (objects : List VObject) (n : Names) : Option (List VObject) :=
  GeneratedPackage.addFinite objects (package n)

theorem addFinite_correct (objects : List VObject) (n : Names) :
    (addFinite objects n).map environment = add (environment objects) n := by
  exact (GeneratedPackage.addFinite_correct objects (package n)).trans
    (add_eq_package _ _).symm

/-- Recognize first, then generate and insert the checked schema. -/
def admit (objects : List VObject) (d : VInductDecl) : Option (List VObject) := do
  let n ← recognize d
  addFinite objects n

theorem admit_sound {objects objects' : List VObject} {d : VInductDecl}
    (henv : (environment objects).Ordered) (h : admit objects d = some objects') :
    ∃ n, d = declaration n ∧ (environment objects').Ordered ∧
      environment objects ≤ environment objects' := by
  obtain ⟨n, hn, added⟩ := Option.bind_eq_some_iff.mp h
  have henv' : add (environment objects) n = some (environment objects') := by
    rw [← addFinite_correct, added]
    rfl
  exact ⟨n, recognize_sound hn, ordered n henv henv', monotone henv'⟩

end VibeMath.Research.UnaryInductiveAdmission
