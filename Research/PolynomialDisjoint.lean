import Research.PolynomialChecker
import Research.WrapperAdmissionChecker
import Research.UnaryInductiveChecker

/-! The polynomial shape is disjoint from the Sort-polymorphic wrapper and
unparameterized unary schemas. This justifies unique checker dispatch. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialAdmission

theorem not_wrapper (s : Schema) :
    WrapperAdmission.recognize (PolynomialConstructors.declaration s.typeName s.constructors) =
      none := by
  cases h : WrapperAdmission.recognize
      (PolynomialConstructors.declaration s.typeName s.constructors) with
  | none => rfl
  | some n =>
    have he := WrapperAdmission.recognize_sound h
    have ht := congrArg (fun d : VInductDecl => (d.types.head?).map (fun t => t.type)) he
    simp [PolynomialConstructors.declaration, PolynomialConstructors.typeHeader,
      WrapperAdmission.declaration, WrapperAdmission.typeHeader] at ht

theorem not_unary (s : Schema) :
    UnaryInductiveAdmission.recognize
      (PolynomialConstructors.declaration s.typeName s.constructors) = none := by
  cases h : UnaryInductiveAdmission.recognize
      (PolynomialConstructors.declaration s.typeName s.constructors) with
  | none => rfl
  | some n =>
    have he := UnaryInductiveAdmission.recognize_sound h
    have ht := congrArg VInductDecl.nparams he
    simp [PolynomialConstructors.declaration, UnaryInductiveAdmission.declaration] at ht

end VibeMath.Research.PolynomialAdmission
