import Std

/-!
# An abstract, conditional incompleteness argument

STATUS: This file does NOT prove incompleteness of Lean's own logic.
It verifies a piece of the argument with its obligations exposed as parameters.
In particular, it does not construct an encoding of Lean, its provability
predicate, or a diagonal sentence for Lean.

`T.Proves p` means provability in the OBJECT theory T. A Lean proof of that
proposition is a proof in the HOST theory about T. These are different levels.

The first result needs consistency and a suitable diagonal sentence.
The two-sided result below additionally needs reflection for one boxed sentence.
That is a stronger hypothesis than consistency: this is NOT Rosser's theorem.

The final counterexample checks this distinction: the small interface can admit
a consistent COMPLETE theory with a diagonal witness. Thus we cannot quietly
drop reflection or pretend the interface already captures arithmetic syntax.

## Research audit, 2026-11-15

This standard-library-only module does not import the following sources.
The separate `research/foundation/Research.lean` package now imports the pinned
Foundation revision, applies its Gödel–Rosser theorem, and establishes PA's
incompleteness. It also imports a patched, pinned Lean4Lean and proves scope
and typing preservation for an arithmetic translation, plus a conditional
transfer theorem with Lean-specific obligations still exposed as parameters.
The research client builds with only Lean's standard axiom dependencies.

* Foundation revision fbcfee52cb4a892087fa978366282a9ebd844f29, file
  Foundation/FirstOrder/Incompleteness/RosserProvability.lean:
  `FFL.FirstOrder.Arithmetic.incomplete_GR_of_RE` applies to an r.e.
  ArithmeticTheory extending IΣ₁, assuming consistency. It does not directly
  instantiate that theory with Lean. This revision uses Lean v4.35.0.
  https://github.com/FormalizedFormalLogic/Foundation/blob/fbcfee52cb4a892087fa978366282a9ebd844f29/Foundation/FirstOrder/Incompleteness/RosserProvability.lean

* Lean4Lean revision 67f63b0c818920dfaed2ad07ccff187a6a8fe1e3, files
  Lean4Lean/Theory/Typing/Basic.lean and Env.lean: `VEnv.HasType` describes
  typing derivations, and `VDecl.WF.axiom` admits arbitrary well-typed axioms.
  An environment being well formed alone does not establish the intended
  restriction to standard axioms. This revision uses Lean v4.33.0-rc2.
  https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Env.lean

The present learning project remains on its installed Lean v4.24.0.

## Remaining obligations for the original self-incompleteness target

1. Fix a concrete specification/version of Lean's logic and allowed axioms;
   distinguish it from the implementation of a particular kernel checker.
2. Encode its expressions, admissible declaration histories, and derivations.
   Prove effective enumerability; do not assume that abstract definitional
   equality is decidable.
3. Connect arithmetic syntax and derivations to this encoding, with the
   required preservation/reflection and arithmetic-strength proofs. Merely
   embedding a weaker incomplete theory does NOT prove its extension incomplete.
4. Instantiate the checked transfer theorem in `research/foundation`; the
   Rosser sentence construction itself is supplied by Foundation.
5. Retain target consistency as an explicit hypothesis. Audit the resulting
   theorem's assumptions and the correspondence with the chosen Lean theory.

No `Theory` instance claiming to represent Lean is supplied here. In particular,
the semantic counterexample below must not be mistaken for such an instance.
-/

namespace VibeMath.Incompleteness

/-- Abstract rules to be justified for any eventual concrete target theory. -/
structure Theory where
  Sentence : Type
  Proves : Sentence → Prop
  bottom : Sentence
  implies : Sentence → Sentence → Sentence
  box : Sentence → Sentence
  mp : ∀ {p q}, Proves (implies p q) → Proves p → Proves q
  compose : ∀ {p q r},
    Proves (implies p q) → Proves (implies q r) → Proves (implies p r)
  doubleNegation : ∀ p,
    Proves (implies (implies (implies p bottom) bottom) p)
  explosion : ∀ p, Proves (implies bottom p)
  /-- Internalize an existing object-theory proof. This is an obligation,
  not something that holds for an arbitrary function called `box`. -/
  necessitate : ∀ {p}, Proves p → Proves (box p)

def Theory.neg (T : Theory) (p : T.Sentence) : T.Sentence :=
  T.implies p T.bottom

def Theory.Consistent (T : Theory) : Prop := ¬ T.Proves T.bottom

def Theory.Complete (T : Theory) : Prop :=
  ∀ p, T.Proves p ∨ T.Proves (T.neg p)

def Theory.Incomplete (T : Theory) : Prop :=
  ∃ p, ¬ T.Proves p ∧ ¬ T.Proves (T.neg p)

/-- A sentence G internally equivalent to "G is not provable in T".
Constructing this for an actual encoded theory is substantial missing work. -/
structure DiagonalWitness (T : Theory) where
  sentence : T.Sentence
  forward : T.Proves (T.implies sentence (T.neg (T.box sentence)))
  backward : T.Proves (T.implies (T.neg (T.box sentence)) sentence)

/-- If T proved G, it would prove both box G and its negation. -/
theorem diagonal_unprovable (T : Theory) (G : DiagonalWitness T)
    (consistent : T.Consistent) : ¬ T.Proves G.sentence := by
  intro proofOfG
  have proofOfBoxG : T.Proves (T.box G.sentence) := T.necessitate proofOfG
  have proofOfNotBoxG : T.Proves (T.neg (T.box G.sentence)) :=
    T.mp G.forward proofOfG
  have contradiction : T.Proves T.bottom := T.mp proofOfNotBoxG proofOfBoxG
  exact consistent contradiction

/-- Reflection here says that if T proves "G is provable", then G really
has a T-proof. This assumption is explicit and is not proved from consistency. -/
theorem diagonal_independent_of_reflection (T : Theory) (G : DiagonalWitness T)
    (consistent : T.Consistent)
    (reflect : T.Proves (T.box G.sentence) → T.Proves G.sentence) :
    ¬ T.Proves G.sentence ∧ ¬ T.Proves (T.neg G.sentence) := by
  have noProof := diagonal_unprovable T G consistent
  constructor
  · exact noProof
  · intro proofOfNotG
    have proofOfNotNotBoxG : T.Proves (T.neg (T.neg (T.box G.sentence))) :=
      T.compose G.backward proofOfNotG
    have proofOfBoxG : T.Proves (T.box G.sentence) :=
      T.mp (T.doubleNegation (T.box G.sentence)) proofOfNotNotBoxG
    exact noProof (reflect proofOfBoxG)

theorem incomplete_of_diagonal_and_reflection (T : Theory) (G : DiagonalWitness T)
    (consistent : T.Consistent)
    (reflect : T.Proves (T.box G.sentence) → T.Proves G.sentence) :
    T.Incomplete :=
  ⟨G.sentence, diagonal_independent_of_reflection T G consistent reflect⟩

/-- Why an unconditional assertion of self-incompleteness would imply
self-consistency: a contradiction in T would prove every sentence. -/
theorem incomplete_implies_consistent (T : Theory) (h : T.Incomplete) :
    T.Consistent := by
  obtain ⟨p, noProof, _⟩ := h
  intro proofOfFalse
  exact noProof (T.mp (T.explosion p) proofOfFalse)

/-! A counterexample to dropping the reflection/encoding obligations.
This is a semantic example, not an effectively axiomatized arithmetic theory.
Its `box` always means True, so it is deliberately NOT a faithful encoding
of provability. Necessitation alone does not detect that defect. -/

private def semanticExample : Theory where
  Sentence := Prop
  Proves p := p
  bottom := False
  implies p q := p → q
  box _ := True
  mp := fun h hp => h hp
  compose := fun hpq hqr hp => hqr (hpq hp)
  doubleNegation := fun _ => Classical.byContradiction
  explosion := fun _ => False.elim
  necessitate := fun _ => True.intro

private def semanticDiagonal : DiagonalWitness semanticExample where
  sentence := False
  forward := fun h => False.elim h
  backward := fun h => h True.intro

/-- The abstract rules and diagonal witness by themselves do not suffice
to derive two-sided incompleteness from consistency. -/
theorem consistent_complete_example :
    ∃ T : Theory, T.Consistent ∧ T.Complete ∧ Nonempty (DiagonalWitness T) := by
  refine ⟨semanticExample, ?_, ?_, ⟨semanticDiagonal⟩⟩
  · intro h
    exact h
  · intro p
    exact Classical.em p

#print axioms diagonal_unprovable
#print axioms incomplete_of_diagonal_and_reflection
#print axioms incomplete_implies_consistent
#print axioms consistent_complete_example

end VibeMath.Incompleteness
