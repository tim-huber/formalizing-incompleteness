import Research.SourceInduction
import Research.ArithmeticCertificateInstance

/-!
The infinite induction part of arithmetic strength is now derived. The
remaining arithmetic hypothesis is the finite theory PA-minus (including its
finite equality axioms), together with precise standard-constant lookups.
-/

open FFL FFL.FirstOrder Lean4Lean
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.ArithmeticStrength

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, ExistentialRules.existsIntroType⟩)
    (elimType : env.constants ``Exists.elim = some ⟨1, ExistentialRules.existsElimType⟩)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, EqualityRules.eqNdrecType⟩)
    (addOne : env.constants ``Nat.add_one = some ⟨0, EqualityRules.addOneType⟩)
    (recursor : env.constants ``Nat.rec = some ⟨1, Induction.natRecType⟩)
    (base : ∀ φ ∈ 𝗣𝗔⁻, LeanTarget.Provable env (LeanSyntax.formula φ))

include ordered A S introType elimType ndrec addOne recursor base in
theorem peano (φ : ArithmeticSentence) (hφ : φ ∈ 𝗣𝗔) :
    LeanTarget.Provable env (LeanSyntax.formula φ) := by
  rcases hφ with h | h
  · exact base φ h
  · exact SourceInduction.proves_scheme ordered A S introType elimType ndrec addOne recursor
      Set.univ φ h

include ordered A S introType elimType ndrec addOne recursor base in
theorem isigma_one (φ : ArithmeticSentence) (hφ : φ ∈ 𝗜𝚺₁) :
    LeanTarget.Provable env (LeanSyntax.formula φ) := by
  rcases hφ with h | h
  · exact base φ h
  · exact SourceInduction.proves_scheme ordered A S introType elimType ndrec addOne recursor
      _ φ h

/-- The finite-environment endpoint now requires neither a certificate hypothesis
nor an infinite family of induction proofs. The finite PA-minus proofs and the
standard environment/admission obligations still remain to be constructed. -/
theorem independent_arithmetic (objects : List VObject)
    (signature : LeanTyping.Signature (FiniteCertificates.environment objects))
    (ordered : (FiniteCertificates.environment objects).Ordered)
    (logic : PropositionalRules.Signature (FiniteCertificates.environment objects))
    (existsIntro : (FiniteCertificates.environment objects).constants ``Exists.intro =
      some ⟨1, ExistentialRules.existsIntroType⟩)
    (existsElim : (FiniteCertificates.environment objects).constants ``Exists.elim =
      some ⟨1, ExistentialRules.existsElimType⟩)
    (ndrec : (FiniteCertificates.environment objects).constants ``Eq.ndrec =
      some ⟨2, EqualityRules.eqNdrecType⟩)
    (addOne : (FiniteCertificates.environment objects).constants ``Nat.add_one =
      some ⟨0, EqualityRules.addOneType⟩)
    (recursor : (FiniteCertificates.environment objects).constants ``Nat.rec =
      some ⟨1, Induction.natRecType⟩)
    (base : ∀ φ ∈ 𝗣𝗔⁻,
      LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.formula φ))
    (consistent : ¬ LeanTarget.Provable (FiniteCertificates.environment objects) LeanSyntax.falseExpr) :
    ∃ φ : ArithmeticSentence,
      (FiniteCertificates.environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.formula φ) ∧
      ¬ LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.notExpr (LeanSyntax.formula φ)) :=
  ArithmeticCertificateInstance.independent_arithmetic objects signature ordered logic existsIntro existsElim
    (isigma_one ordered signature logic existsIntro existsElim ndrec addOne recursor base) consistent

end VibeMath.Research.ArithmeticStrength
