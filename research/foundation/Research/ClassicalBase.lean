import Research.ExcludedMiddle
import Research.EnvironmentSignatures

/-! The fixed classical core: environment inclusion, ordering, signatures,
and sentence typing. Facts about subsequent declaration histories are in
ClassicalBaseExtensions.lean. The environment data itself is unchanged. -/

open Lean4Lean

namespace VibeMath.Research.ClassicalBase

open FiniteCertificates

/-- The fixed classical environment through the derived excluded-middle declaration, before adding
arithmetic axioms. -/
def objects : List VObject := ExcludedMiddle.objects

theorem extends_classical : environment ClassicalAxioms.objects ≤ environment objects :=
  VEnv.LE.trans FunctionExtensionality.extends_classical
    (VEnv.LE.trans ChoiceWitness.history.monotone
      (VEnv.LE.trans SubtypeDefinitions.history.monotone
        (VEnv.LE.trans SubtypeProperty.step.monotone
          (VEnv.LE.trans ChoiceDefinitions.history.monotone
            (VEnv.LE.trans ChoiceCongruence.step.monotone
              (VEnv.LE.trans DiaconescuPrelude.history.monotone
                (VEnv.LE.trans DiaconescuPredicates.step.monotone ExcludedMiddle.history.monotone)))))))

theorem extends_logic : environment LogicalEliminators.objects ≤ environment objects :=
  VEnv.LE.trans ClassicalAxioms.extends_logic extends_classical

theorem base_ordered : (environment objects).Ordered := ExcludedMiddle.base_ordered

theorem arithmetic_signature : LeanTyping.Signature (environment objects) :=
  LogicalEliminators.arithmetic_signature.mono extends_logic

theorem logic : PropositionalRules.Signature (environment objects) :=
  LogicalEliminators.logic_of_extension extends_logic rfl (by decide)

theorem sentence_typed (φ : FFL.FirstOrder.ArithmeticSentence) :
    (environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) :=
  arithmetic_signature.sentence_typed φ

theorem zeroLtOne : LeanTarget.Provable (environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) :=
  NatOrderProofs.zeroLtOne_of_extension (VEnv.LE.trans LogicalEliminators.extends_arithmetic extends_logic)

end VibeMath.Research.ClassicalBase
