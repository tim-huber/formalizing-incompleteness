import Research.WrapperAdmissionChecker
import Research.UnaryInductiveChecker
import Research.PolynomialDisjoint

/-! A closed catalog of proved inductive schemas. Classification precedes
freshness checking; an insertion failure never falls through to another schema. -/

open Lean4Lean

namespace VibeMath.Research.InductiveAdmissionChecker

/-- Supported shapes carry their global names and, for polynomials, finite field descriptions. -/
abbrev Schema := WrapperAdmission.Names ⊕ UnaryInductiveAdmission.Names ⊕ PolynomialAdmission.Schema

/-- The exact input declaration for a supported schema. -/
def declaration : Schema → VInductDecl
  | .inl n => WrapperAdmission.declaration n
  | .inr (.inl n) => UnaryInductiveAdmission.declaration n
  | .inr (.inr n) => PolynomialConstructors.declaration n.typeName n.constructors

/-- Classify only declarations recognized by a proved generator. -/
def recognize (d : VInductDecl) : Option Schema :=
  match WrapperAdmission.recognize d with
  | some n => some (.inl n)
  | none => match UnaryInductiveAdmission.recognize d with
    | some n => some (.inr (.inl n))
    | none => (PolynomialAdmission.recognize d).map (Sum.inr ∘ Sum.inr)

theorem recognize_declaration (s : Schema) : recognize (declaration s) = some s := by
  cases s with
  | inl n => simp [recognize, declaration, WrapperAdmission.recognize_declaration]
  | inr s =>
    cases s with
    | inl n =>
      have hw : WrapperAdmission.recognize (UnaryInductiveAdmission.declaration n) = none := rfl
      simp only [recognize, declaration, hw, UnaryInductiveAdmission.recognize_declaration]
    | inr n =>
      simp only [recognize, declaration, PolynomialAdmission.not_wrapper,
        PolynomialAdmission.not_unary, PolynomialAdmission.recognize_declaration,
        Option.map_some, Function.comp_apply]

theorem recognize_sound {d : VInductDecl} {s : Schema} (h : recognize d = some s) :
    d = declaration s := by
  unfold recognize at h
  split at h
  · cases h
    exact WrapperAdmission.recognize_sound (by assumption)
  · split at h
    · cases h
      exact UnaryInductiveAdmission.recognize_sound (by assumption)
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      exact PolynomialAdmission.recognize_sound hn

/-- Insert the schema's generated package, including every freshness check. -/
def addFinite (objects : List VObject) : Schema → Option (List VObject)
  | .inl n => WrapperAdmission.addFinite objects n
  | .inr (.inl n) => UnaryInductiveAdmission.addFinite objects n
  | .inr (.inr n) => PolynomialAdmission.addFinite objects n

/-- Recognize an input before applying its uniquely selected update. -/
def admit (objects : List VObject) (d : VInductDecl) : Option (List VObject) := do
  let s ← recognize d
  addFinite objects s

@[simp] theorem admit_declaration (objects : List VObject) (s : Schema) :
    admit objects (declaration s) = addFinite objects s := by
  simp [admit, recognize_declaration]

end VibeMath.Research.InductiveAdmissionChecker
