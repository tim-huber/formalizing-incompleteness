import Research.LogicalInterface
import Research.Transfer
import Research.LeanTyping
import Research.DerivationTranslation

/-!
# The Lean4Lean target and its outstanding obligations

Provability here is Lean4Lean's actual `VEnv.HasType` judgment, with closed
terms and no free universe parameters. The environment is still a parameter:
this file does NOT claim that an arbitrary `VEnv` is Lean's standard theory.
Selecting and validating a fixed environment with a precise axiom policy is
part of the remaining project.

The final theorem returns a *well-typed arithmetic proposition*, rather than
calling arbitrary untypable syntax an independent sentence. The hypotheses
are bundled as obligations, with no `axiom`, `sorry`, or fabricated instance
used to supply them.
-/

open FFL FFL.FirstOrder FFL.Entailment Lean4Lean
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.LeanTarget

/-- A closed proof term in the formal core typing relation. This is not a
claim about running the production C++ kernel executable. -/
def Provable (env : VEnv) (p : VExpr) : Prop :=
  ∃ proof : VExpr, env.HasType 0 [] proof p

/-- The object proof system of closed core expressions and their provability in a specified fixed
environment. -/
def system (env : VEnv) : ProofSystem where
  Sentence := VExpr
  Proves := Provable env
  falsum := LeanSyntax.falseExpr
  neg := LeanSyntax.notExpr

/-- The arithmetic theory whose axioms are exactly the sentences with provable core translations. -/
def arithmeticTheory (env : VEnv) : ArithmeticTheory :=
  arithmeticConsequences (system env) LeanSyntax.formula

/-- Each field is real mathematical work, not an automatically available
instance. In particular, no value of this structure for standard Lean has
been constructed in this project. -/
structure Obligations (env : VEnv) extends LogicalInterface env where
  /-- A computable and exact proof certificate predicate, not just a syntax encoding. -/
  certificates : ArithmeticCertificates (system env) LeanSyntax.formula
  /-- Prove the arithmetic axioms, including all required induction instances. -/
  arithmetic : ∀ φ ∈ 𝗜𝚺₁, Provable env (LeanSyntax.formula φ)

theorem Obligations.typed {env : VEnv} (O : Obligations env) (φ : ArithmeticSentence) :
    env.HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) := O.signature.sentence_typed φ

/-- Negation is now a derived theorem, no longer an obligation field. -/
theorem Obligations.negation {env : VEnv} (O : Obligations env) (φ : ArithmeticSentence)
    (h : Provable env (LeanSyntax.notExpr (LeanSyntax.formula φ))) :
    Provable env (LeanSyntax.formula (∼φ)) :=
  NegationTranslation.negation_compatible O.ordered O.signature O.logic O.existsIntro φ h

/-- Complete first-order deduction preservation is now derived as well. -/
theorem Obligations.deduction {env : VEnv} (O : Obligations env) (φ : ArithmeticSentence)
    (h : arithmeticTheory env ⊢ φ) : Provable env (LeanSyntax.formula φ) :=
  DerivationTranslation.theory_proof O.ordered O.signature O.logic O.existsIntro O.existsElim
    (arithmeticTheory env) (fun _ hφ => hφ) φ h

/-- Assemble the generic arithmetic bridge from the target's negation and deduction obligations. -/
def Obligations.bridge {env : VEnv} (O : Obligations env) : ArithmeticBridge (system env) where
  translate := LeanSyntax.formula
  false_preserved := rfl
  negation_compatible := O.negation
  deduction_closed := O.deduction

/-- The conditional endpoint, with all unfinished work visible in `O`.
It is deliberately NOT named `lean_is_incomplete`. -/
theorem independent_arithmetic_of_obligations {env : VEnv} (O : Obligations env)
    (consistent : ¬ Provable env LeanSyntax.falseExpr) :
    ∃ φ : ArithmeticSentence,
      env.HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable env (LeanSyntax.formula φ) ∧
      ¬ Provable env (LeanSyntax.notExpr (LeanSyntax.formula φ)) := by
  let : O.bridge.theory.RE := O.certificates.theory_re
  let : 𝗜𝚺₁ ⪯ O.bridge.theory := O.bridge.strength_of_axioms O.arithmetic
  obtain ⟨φ, hp, hn⟩ := O.bridge.independent_translation_of_consistent consistent
  exact ⟨φ, O.typed φ, hp, hn⟩

#print axioms independent_arithmetic_of_obligations

end VibeMath.Research.LeanTarget
