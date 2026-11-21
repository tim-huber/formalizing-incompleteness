import Research.WrapperAdmissionChecker
import Research.UnaryInductiveChecker

/-! A closed catalog of proved inductive schemas. Classification precedes
freshness checking; an insertion failure never falls through to another schema. -/

open Lean4Lean

namespace VibeMath.Research.InductiveAdmissionChecker

/-- The currently supported schemas, carrying only their explicit names. -/
abbrev Schema := WrapperAdmission.Names ⊕ UnaryInductiveAdmission.Names

/-- The exact input declaration for a supported schema. -/
def declaration : Schema → VInductDecl
  | .inl n => WrapperAdmission.declaration n
  | .inr n => UnaryInductiveAdmission.declaration n

/-- Classify only declarations recognized by a proved generator. -/
def recognize (d : VInductDecl) : Option Schema :=
  match WrapperAdmission.recognize d with
  | some n => some (.inl n)
  | none => (UnaryInductiveAdmission.recognize d).map Sum.inr

theorem recognize_declaration (s : Schema) : recognize (declaration s) = some s := by
  cases s with
  | inl n => simp [recognize, declaration, WrapperAdmission.recognize_declaration]
  | inr n =>
    have hw : WrapperAdmission.recognize (UnaryInductiveAdmission.declaration n) = none := rfl
    simp only [recognize, declaration, hw, UnaryInductiveAdmission.recognize_declaration,
      Option.map_some]

theorem recognize_sound {d : VInductDecl} {s : Schema} (h : recognize d = some s) :
    d = declaration s := by
  unfold recognize at h
  split at h
  · cases h
    exact WrapperAdmission.recognize_sound (by assumption)
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    exact UnaryInductiveAdmission.recognize_sound hn

/-- Insert the schema's generated package, including every freshness check. -/
def addFinite (objects : List VObject) : Schema → Option (List VObject)
  | .inl n => WrapperAdmission.addFinite objects n
  | .inr n => UnaryInductiveAdmission.addFinite objects n

/-- Recognize an input before applying its uniquely selected update. -/
def admit (objects : List VObject) (d : VInductDecl) : Option (List VObject) := do
  let s ← recognize d
  addFinite objects s

@[simp] theorem admit_declaration (objects : List VObject) (s : Schema) :
    admit objects (declaration s) = addFinite objects s := by
  simp [admit, recognize_declaration]

end VibeMath.Research.InductiveAdmissionChecker
