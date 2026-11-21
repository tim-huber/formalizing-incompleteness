import Research.GeneratedPackage
import Research.FiniteUpdates

/-! Executable finite-object updates for generated packages, with exact agreement
with the abstract environment operations, including name-collision failures. -/

open Lean4Lean

namespace VibeMath.Research.GeneratedPackage

open FiniteCertificates FiniteAdmission

/-- Insert each generated header in order into finite environment data. -/
def addHeadersFinite (objects : List VObject) : List (Lean.Name × VConstant) →
    Option (List VObject)
  | [] => some objects
  | (name, ci) :: rest =>
      (addConstant objects name ci).bind (fun next => addHeadersFinite next rest)

/-- Prepend each equation as it is added, retaining the same chronological semantics. -/
def addEquationsFinite (objects : List VObject) : List VDefEq → List VObject
  | [] => objects
  | eq :: rest => addEquationsFinite (.defeq eq :: objects) rest

/-- The finite implementation of generated package insertion. -/
def addFinite (objects : List VObject) (p : Package) : Option (List VObject) :=
  (addHeadersFinite objects p.headers).map (fun next => addEquationsFinite next p.equations)

theorem addHeadersFinite_correct (objects : List VObject)
    (headers : List (Lean.Name × VConstant)) :
    (addHeadersFinite objects headers).map environment = addHeaders (environment objects) headers := by
  induction headers generalizing objects with
  | nil => rfl
  | cons entry rest ih =>
    simp only [addHeadersFinite, addHeaders, ← addConstant_correct]
    cases h : addConstant objects entry.1 entry.2 with
    | none => rfl
    | some next => exact ih next

theorem addEquationsFinite_correct (objects : List VObject) (equations : List VDefEq) :
    environment (addEquationsFinite objects equations) =
      addEquations (environment objects) equations := by
  induction equations generalizing objects with
  | nil => rfl
  | cons eq rest ih =>
    simpa only [addEquationsFinite, addEquations, equation_environment] using
      ih (.defeq eq :: objects)

/-- The concrete update represents the abstract update exactly, whether it succeeds or fails. -/
theorem addFinite_correct (objects : List VObject) (p : Package) :
    (addFinite objects p).map environment = add (environment objects) p := by
  unfold addFinite add
  rw [← addHeadersFinite_correct]
  cases addHeadersFinite objects p.headers with
  | none => rfl
  | some next => simp only [Option.map_some, addEquationsFinite_correct]

end VibeMath.Research.GeneratedPackage
