import Research.DeclarationCoding

/-! Executable structural equality for inductive declaration inputs, using the
existing lossless record encodings. Explicit instance names avoid compiler-generated
foreign-type names in the linter interface. -/

open Lean4Lean

namespace VibeMath.Research.DeclarationEquality

open DeclarationCoding

instance instDecidableEqVConstVal : DecidableEq VConstVal := fun a b =>
  decidable_of_iff (constValEquivalence a = constValEquivalence b)
    constValEquivalence.injective.eq_iff

instance instDecidableEqVInductiveType : DecidableEq VInductiveType := fun a b =>
  decidable_of_iff (inductiveTypeEquivalence a = inductiveTypeEquivalence b)
    inductiveTypeEquivalence.injective.eq_iff

instance instDecidableEqVInductDecl : DecidableEq VInductDecl := fun a b =>
  decidable_of_iff (inductDeclEquivalence a = inductDeclEquivalence b)
    inductDeclEquivalence.injective.eq_iff

end VibeMath.Research.DeclarationEquality
