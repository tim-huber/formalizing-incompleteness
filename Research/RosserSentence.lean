import Research.DerivedArithmeticExtensions

/-! The Rosser sentence for the derived arithmetic core and all its supported
declaration histories. Its syntax is defined before assuming consistency.
The proof numbers compared inside the sentence belong to Foundation's arithmetic
proof system for the Craig presentation of the core's arithmetic consequences. -/

open FFL FFL.FirstOrder FFL.Entailment
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.DerivedArithmeticExtensions

/-- The first-order theory axiomatized by the arithmetic translations the core proves. -/
def consequenceTheory : ArithmeticTheory := (ExtensionBridge.bridge context).theory

instance : consequenceTheory.RE :=
  ExtensionArithmetic.arithmeticTheory_re DerivedArithmeticCore.objects

/-- The arithmetic sentence that denies its own Rosser provability. -/
noncomputable def rosserSentence : ArithmeticSentence :=
  Arithmetic.fixedpoint “x. ¬!consequenceTheory.craig.rosserProvable.val x”

/-- Weak arithmetic proves what the sentence says about its own code. -/
theorem rosserSentence_fixedPoint :
    𝗜𝚺₁ ⊢ rosserSentence 🡘 ∼consequenceTheory.craig.rosserPred rosserSentence := by
  simpa [rosserSentence] using
    Arithmetic.diagonal (T := 𝗜𝚺₁) “x. ¬!consequenceTheory.craig.rosserProvable.val x”

/-- In the natural numbers, R says that every arithmetic proof of R has a
strictly smaller proof of its negation in the same presentation. -/
theorem rosserSentence_meaning : ℕ↓[ℒₒᵣ] ⊧ rosserSentence ↔
    ∀ p : ℕ, Proof consequenceTheory.craig p ⌜rosserSentence⌝ →
      ∃ q < p, Proof consequenceTheory.craig q ⌜∼rosserSentence⌝ := by
  apply Iff.trans <| Semantics.models_iff.mp <|
    models_of_provable (T := 𝗜𝚺₁) inferInstance rosserSentence_fixedPoint
  simp [models_iff, rosser_quote_def₀]

/-- The sentence is a closed proposition in the initial modeled environment. -/
theorem rosserSentence_typed :
    (FiniteCertificates.environment DerivedArithmeticCore.objects).HasType 0 []
      (LeanSyntax.formula rosserSentence) (.sort .zero) :=
  context.signature.sentence_typed rosserSentence

/-- No supported history proves the named sentence or its object-language negation
if the entire extension system is consistent. -/
theorem rosserSentence_independent (consistent : Consistent) :
    ¬ Provable (LeanSyntax.formula rosserSentence) ∧
    ¬ Provable (LeanSyntax.notExpr (LeanSyntax.formula rosserSentence)) := by
  let B := ExtensionBridge.bridge context
  let : FFL.Entailment.Consistent consequenceTheory := B.consistent consistent
  let : 𝗜𝚺₁ ⪯ consequenceTheory := B.strength_of_axioms fun φ hφ =>
    ⟨[], _, .nil, DerivedArithmeticCore.arithmetic φ hφ⟩
  have independent : Independent consequenceTheory.craig rosserSentence :=
    ProvabilityAbstraction.rosser_independent (𝔅 := consequenceTheory.craig.rosserProvability)
  have toCraig {φ : ArithmeticSentence} (h : Provable (LeanSyntax.formula φ)) :
      consequenceTheory.craig ⊢ φ :=
    WeakerThan.pbl (𝓢 := consequenceTheory) ((B.provable_iff φ).mpr h)
  exact ⟨fun h => independent.1 (toCraig h),
    fun h => independent.2 (toCraig (B.negation_compatible rosserSentence h))⟩

/-- A worked example in the very proof predicate compared by R: 16,515 encodes
the one-step truth-introduction proof with singleton conclusion {⊤}. -/
theorem truthProofCode : Proof consequenceTheory.craig (16515 : ℕ) ⌜(⊤ : ArithmeticSentence)⌝ := by
  let d : consequenceTheory.craig ⊢₂! ((⊤ : ArithmeticSentence) : Proposition ℒₒᵣ) :=
    LK2.Derivation.verum (by simp)
  have code : (⌜d⌝ : ℕ) = 16515 := by
    rw [show (⌜d⌝ : ℕ) = verumIntro ⌜({(⊤ : Proposition ℒₒᵣ)} : Finset _)⌝ from
      LK2.Derivation.quote_verum (V := ℕ) (T := consequenceTheory.craig)
        (Γ := {(⊤ : Proposition ℒₒᵣ)}) (by simp)]
    rw [LK2.Derivation.Sequent.quote_singleton (V := ℕ) (⊤ : Proposition ℒₒᵣ),
      Semiformula.quote_verum (L := ℒₒᵣ), singleton_def, exp_nat_eq_two_pow]
    simp only [qqVerum, verumIntro, nat_pair_eq]
    decide
  exact code ▸ proof_of_quote_proof2 d

end VibeMath.Research.DerivedArithmeticExtensions
