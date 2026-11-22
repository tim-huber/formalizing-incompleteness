import Foundation.FirstOrder.Incompleteness.RosserProvability

/-!
# Transfer incompleteness from arithmetic consequences to a target proof system

This module reuses Foundation's Gödel–Rosser theorem. It does not construct a
new diagonal sentence or assume one exists for the target.

Given a translation into a target system, define an arithmetic theory whose
AXIOMS are all target-provable translations. The key closure obligation says
that first-order deduction from these axioms produces another target proof.
This yields equivalence of provability, not just an embedding of weak arithmetic.

The remaining explicit obligations are negation compatibility, preservation of
falsehood, recursive enumerability, and arithmetic strength. No field assumes
incompleteness, an independent sentence, or target consistency.
-/

open FFL FFL.FirstOrder FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research

/-- The host can describe provability in any object system. No correctness,
effective-enumeration, or logical-closure properties are silently assumed. -/
structure ProofSystem where
  /-- The syntactic objects on which this system's provability relation is defined. -/
  Sentence : Type
  /-- Object-system provability; no host-level soundness is assumed. -/
  Proves : Sentence → Prop
  /-- The distinguished contradiction whose unprovability defines consistency. -/
  falsum : Sentence
  /-- The object's negation operation, without implicit logical laws. -/
  neg : Sentence → Sentence

/-- Consistency means that the distinguished contradiction has no object-system proof. -/
def ProofSystem.Consistent (S : ProofSystem) : Prop := ¬ S.Proves S.falsum

/-- There is a sentence for which neither it nor its object-level negation is provable. -/
def ProofSystem.Incomplete (S : ProofSystem) : Prop :=
  ∃ p, ¬ S.Proves p ∧ ¬ S.Proves (S.neg p)

/-- Arithmetic sentences whose translations the target proves, used as axioms. -/
def arithmeticConsequences (S : ProofSystem)
    (translate : ArithmeticSentence → S.Sentence) : ArithmeticTheory :=
  {φ | S.Proves (translate φ)}

/-- Obligations for connecting an actual target to the published theorem.
`deduction_closed` is a proof translation obligation, not semantic soundness. -/
structure ArithmeticBridge (S : ProofSystem) where
  /-- Interpret closed arithmetic sentences in the target's sentence type. -/
  translate : ArithmeticSentence → S.Sentence
  /-- Arithmetic falsehood is sent to the target's distinguished contradiction. -/
  false_preserved : translate ⊥ = S.falsum
  /-- A target proof of a negated translation yields the translation of arithmetic negation. -/
  negation_compatible : ∀ φ,
    S.Proves (S.neg (translate φ)) → S.Proves (translate (∼φ))
  /-- First-order consequences of translated target theorems remain target-provable. -/
  deduction_closed : ∀ φ,
    arithmeticConsequences S translate ⊢ φ → S.Proves (translate φ)

/-- The arithmetic theory axiomatized by all target-provable translations. -/
def ArithmeticBridge.theory {S : ProofSystem} (B : ArithmeticBridge S) : ArithmeticTheory :=
  arithmeticConsequences S B.translate

/-- A concrete route to the RE obligation. A certificate may encode a proof
tree, computation trace, or declaration history. `correct` must account for
ALL target proofs of translated sentences, in both directions. Merely having
a Lean function or a `Decidable` instance is not a proof of computability. -/
structure ArithmeticCertificates (S : ProofSystem)
    (translate : ArithmeticSentence → S.Sentence) where
  /-- Verification relation on an arithmetic sentence and a natural-number proof certificate. -/
  accepts : ArithmeticSentence × Nat → Prop
  /-- Verification is computable in Foundation's formal model of computation. -/
  computable : ComputablePred accepts
  /-- Certificates characterize all target proofs of translations, in both directions. -/
  correct : ∀ φ, (∃ certificate, accepts (φ, certificate)) ↔ S.Proves (translate φ)

theorem ArithmeticCertificates.theory_re {S : ProofSystem}
    {translate : ArithmeticSentence → S.Sentence}
    (C : ArithmeticCertificates S translate) :
    (arithmeticConsequences S translate).RE :=
  ⟨C.computable.to_re.projection.of_eq C.correct⟩

/-- Arithmetic strength reduces to proving each axiom of IΣ₁ in the target;
the axiom schema remains an infinite, quantified obligation. -/
theorem ArithmeticBridge.strength_of_axioms {S : ProofSystem}
    (B : ArithmeticBridge S)
    (h : ∀ φ ∈ 𝗜𝚺₁, S.Proves (B.translate φ)) : 𝗜𝚺₁ ⪯ B.theory :=
  Axiomatized.le_of_subset h

/-- One direction is closure; the other holds because each target-provable
translation is, by definition, an axiom of the arithmetic theory. -/
theorem ArithmeticBridge.provable_iff {S : ProofSystem} (B : ArithmeticBridge S)
    (φ : ArithmeticSentence) : B.theory ⊢ φ ↔ S.Proves (B.translate φ) := by
  constructor
  · exact B.deduction_closed φ
  · intro h
    exact by_axm h

/-- Only the target's consistency is assumed, and it implies consistency of
the associated arithmetic theory. -/
theorem ArithmeticBridge.consistent {S : ProofSystem} (B : ArithmeticBridge S)
    (h : S.Consistent) : Consistent B.theory := by
  apply consistent_iff_unprovable_bot.mpr
  intro proofOfFalse
  apply h
  rw [← B.false_preserved]
  exact (B.provable_iff ⊥).mp proofOfFalse

/-- The complete, checked transfer step. To instantiate it with Lean, one must
actually implement B and prove RE and arithmetic strength for its theory. -/
theorem ArithmeticBridge.independent_translation_of_consistent {S : ProofSystem}
    (B : ArithmeticBridge S) [B.theory.RE] [𝗜𝚺₁ ⪯ B.theory]
    (h : S.Consistent) :
    ∃ φ, ¬ S.Proves (B.translate φ) ∧ ¬ S.Proves (S.neg (B.translate φ)) := by
  let : Consistent B.theory := B.consistent h
  have inc := FFL.FirstOrder.Arithmetic.incomplete_GR_of_RE B.theory
  obtain ⟨φ, hφ, hnφ⟩ := inc.indep
  refine ⟨φ, ?_, ?_⟩
  · intro hp
    exact hφ ((B.provable_iff φ).mpr hp)
  · intro hn
    exact hnφ ((B.provable_iff (∼φ)).mpr (B.negation_compatible φ hn))

theorem ArithmeticBridge.incomplete_of_consistent {S : ProofSystem}
    (B : ArithmeticBridge S) [B.theory.RE] [𝗜𝚺₁ ⪯ B.theory]
    (h : S.Consistent) : S.Incomplete := by
  obtain ⟨φ, hp, hn⟩ := B.independent_translation_of_consistent h
  exact ⟨B.translate φ, hp, hn⟩

#print axioms ArithmeticBridge.incomplete_of_consistent

end VibeMath.Research
