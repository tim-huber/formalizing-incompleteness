import Research.EnvironmentSignatures
import Research.ArithmeticSupport
import Research.PeanoMinusBase

/-!
A derived Gödel–Rosser bridge for all completed safe extension histories of a
finite initial interface. Deduction closure uses actual common histories;
recursive enumerability uses the exact admission/proof checker. Full inductive
admission and construction of the standard initial environment remain work.
-/

open Lean4Lean FFL FFL.FirstOrder FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.ExtensionBridge

open FiniteCertificates ExtensionArithmetic

/-- Facts about the initial interface; no field assumes deduction closure,
enumerability, consistency, or an independent sentence. -/
structure Context (objects : List VObject) : Prop extends LogicalInterface (environment objects) where
  ready : HistoryAmalgamation.Ready objects

/-- Compatibility names; the underlying interface lemmas live below this layer. -/
theorem signature_mono {env env' : VEnv} (h : env ≤ env') (A : LeanTyping.Signature env) :
    LeanTyping.Signature env' := A.mono h

theorem logic_mono {env env' : VEnv} (h : env ≤ env') (S : PropositionalRules.Signature env) :
    PropositionalRules.Signature env' := S.mono h

theorem negation {objects : List VObject} (C : Context objects) (φ : ArithmeticSentence)
    (h : Provable (environment objects) (LeanSyntax.notExpr (LeanSyntax.formula φ))) :
    Provable (environment objects) (LeanSyntax.formula (∼φ)) := by
  obtain ⟨ds, env', hh, hp⟩ := h
  exact ⟨ds, env', hh, NegationTranslation.negation_compatible (hh.ordered C.ordered)
    (signature_mono hh.monotone C.signature) (logic_mono hh.monotone C.logic)
    (hh.monotone.constants C.existsIntro) φ hp⟩

theorem deduction {objects : List VObject} (C : Context objects) (φ : ArithmeticSentence)
    (h : arithmeticConsequences (system (environment objects)) LeanSyntax.formula ⊢ φ) :
    Provable (environment objects) (LeanSyntax.formula φ) := by
  classical
  obtain ⟨proof⟩ := h
  obtain ⟨ds, env', hh, hp⟩ := JointProofs.finite_family objects C.ready
    LeanSyntax.formula proof.axioms.toFinset
    (fun ψ _ => ArithmeticSupport.formula_supported objects C.signature ψ)
    (fun ψ hψ => proof.axioms_mem ψ (Multiset.mem_toFinset.mp hψ))
  let T : ArithmeticTheory := {ψ | ψ ∈ proof.axioms}
  have hT : T ⊢ φ := ⟨⟨proof.axioms, fun _ h => h, proof.derivation⟩⟩
  exact ⟨ds, env', hh, DerivationTranslation.theory_proof (hh.ordered C.ordered)
    (signature_mono hh.monotone C.signature) (logic_mono hh.monotone C.logic)
    (hh.monotone.constants C.existsIntro) (hh.monotone.constants C.existsElim)
    T (fun ψ hψ => hp ψ (Multiset.mem_toFinset.mpr hψ)) φ hT⟩

/-- Build the arithmetic bridge from the initial context's proved negation and deduction-closure
properties. -/
def bridge {objects : List VObject} (C : Context objects) :
    ArithmeticBridge (system (environment objects)) where
  translate := LeanSyntax.formula
  false_preserved := rfl
  negation_compatible := negation C
  deduction_closed := deduction C

/-- Independence here covers every finite history of the supplied completed
admission rules, not merely proofs in the initial environment. -/
theorem independent_arithmetic {objects : List VObject} (C : Context objects)
    (arithmetic : ∀ φ ∈ 𝗜𝚺₁, Provable (environment objects) (LeanSyntax.formula φ))
    (consistent : ¬ Provable (environment objects) LeanSyntax.falseExpr) :
    ∃ φ : ArithmeticSentence,
      (environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable (environment objects) (LeanSyntax.formula φ) ∧
      ¬ Provable (environment objects) (LeanSyntax.notExpr (LeanSyntax.formula φ)) := by
  let B := bridge C
  let : B.theory.RE := (certificates objects).theory_re
  let : 𝗜𝚺₁ ⪯ B.theory := B.strength_of_axioms arithmetic
  obtain ⟨φ, hp, hn⟩ := B.independent_translation_of_consistent consistent
  exact ⟨φ, C.signature.sentence_typed φ, hp, hn⟩

/-- The arithmetic-strength hypothesis is reduced to the established finite
base record and standard recursor/equality lookups in the initial interface. -/
theorem independent_of_finite_base {objects : List VObject} (C : Context objects)
    (ndrec : (environment objects).constants ``Eq.ndrec = some ⟨2, EqualityRules.eqNdrecType⟩)
    (reflType : (environment objects).constants ``Eq.refl = some ⟨1, EqualityRules.eqReflType⟩)
    (addOne : (environment objects).constants ``Nat.add_one = some ⟨0, EqualityRules.addOneType⟩)
    (recursor : (environment objects).constants ``Nat.rec = some ⟨1, Induction.natRecType⟩)
    (base : PeanoMinusBase.Proofs (environment objects))
    (consistent : ¬ Provable (environment objects) LeanSyntax.falseExpr) :
    ∃ φ : ArithmeticSentence,
      (environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable (environment objects) (LeanSyntax.formula φ) ∧
      ¬ Provable (environment objects) (LeanSyntax.notExpr (LeanSyntax.formula φ)) := by
  apply independent_arithmetic C _ consistent
  intro φ hφ
  exact ⟨[], environment objects, .nil,
    base.isigma_one
      { toLogicalInterface := C.toLogicalInterface, eqRec := ndrec, eqRefl := reflType,
        addOne, recursor } φ hφ⟩

end VibeMath.Research.ExtensionBridge
