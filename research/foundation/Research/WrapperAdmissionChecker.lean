import Research.WrapperAdmission
import Research.FiniteUpdates

/-!
# Executable recognition and admission of wrappers

The recognizer accepts exactly the declaration schema in `WrapperAdmission`.
The finite update rejects occupied names and generates all three headers and
one equation. Its interpretation agrees with the proved environment update.
The safe-history checker uses this operation for its restricted inductive branch.
Recursive, indexed, mutual, and other inductive shapes remain unsupported here.
-/

open Lean4Lean

namespace VibeMath.Research.WrapperAdmission

open FiniteCertificates FiniteAdmission

/-- Recognize the exact one-parameter, one-field wrapper schema. All declaration
metadata and both supplied types are checked; no supplied recursor is trusted. -/
def recognize : VInductDecl → Option Names
  | { uvars := u, nparams := p, types := [
      { name := t, uvars := tu, type := ty, ctors := [
        { name := c, uvars := cu, type := cty }] }] } =>
    if u = 1 ∧ p = 1 ∧ tu = 1 ∧ cu = 1 ∧
        ty = typeHeader.type ∧ cty = (ctorHeader ⟨t, c⟩).type then some ⟨t, c⟩ else none
  | _ => none

/-- Every generated declaration is recognized, including declarations whose names
will later be rejected by the freshness check. -/
theorem recognize_declaration (n : Names) : recognize (declaration n) = some n := by
  cases n
  simp [recognize, declaration]

/-- Recognition accepts only the fully specified schema, not merely matching names. -/
theorem recognize_sound {d : VInductDecl} {n : Names} (h : recognize d = some n) :
    d = declaration n := by
  unfold recognize at h
  split at h
  · split at h
    · rename_i ht
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
      cases h
      rfl
    · contradiction
  · contradiction

/-- Insert the generated finite package, with a freshness check at every insertion. -/
def addFinite (objects : List VObject) (n : Names) : Option (List VObject) := do
  let objects ← addConstant objects n.typeName typeHeader
  let objects ← addConstant objects n.ctorName (ctorHeader n)
  let objects ← addConstant objects n.recName (recHeader n)
  return .defeq (equation n) :: objects

/-- The executable update and abstract environment operation agree, including failure. -/
theorem addFinite_correct (objects : List VObject) (n : Names) :
    (addFinite objects n).map environment = add (environment objects) n := by
  unfold addFinite add
  rw [← addConstant_correct]
  cases addConstant objects n.typeName typeHeader with
  | none => simp
  | some os₁ =>
    dsimp
    rw [← addConstant_correct]
    cases addConstant os₁ n.ctorName (ctorHeader n) with
    | none => simp
    | some os₂ =>
      dsimp
      rw [← addConstant_correct]
      cases addConstant os₂ n.recName (recHeader n) with
      | none => simp
      | some os₃ => simp [equation_environment]

/-- Distinct fresh names suffice for successful insertion; the result is exactly
three headers and one equation prepended to the previous objects. -/
theorem addFinite_fresh (objects : List VObject) (n : Names)
    (ht : lookupConstant objects n.typeName = none)
    (hc : lookupConstant objects n.ctorName = none)
    (hr : lookupConstant objects n.recName = none)
    (htc : n.typeName ≠ n.ctorName) (htr : n.typeName ≠ n.recName)
    (hcr : n.ctorName ≠ n.recName) :
    addFinite objects n = some
      (.defeq (equation n) :: .const n.recName (recHeader n) ::
        .const n.ctorName (ctorHeader n) :: .const n.typeName typeHeader :: objects) := by
  simp [addFinite, addConstant, lookupConstant, ht, hc, hr, htc, htr, hcr]

/-- Recognize a declaration, then check freshness and generate its entire package. -/
def admit (objects : List VObject) (d : VInductDecl) : Option (List VObject) := do
  let n ← recognize d
  addFinite objects n

/-- A successful executable admission preserves ordering and all prior observations,
and identifies the exact declaration schema it admitted. -/
theorem admit_sound {objects objects' : List VObject} {d : VInductDecl}
    (henv : (environment objects).Ordered) (h : admit objects d = some objects') :
    ∃ n, d = declaration n ∧ (environment objects').Ordered ∧
      environment objects ≤ environment objects' := by
  obtain ⟨n, hn, added⟩ := Option.bind_eq_some_iff.mp h
  have henv' : add (environment objects) n = some (environment objects') := by
    rw [← addFinite_correct, added]
    rfl
  exact ⟨n, recognize_sound hn, ordered n henv henv', monotone henv'⟩

end VibeMath.Research.WrapperAdmission
