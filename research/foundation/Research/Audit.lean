import Research.ArithmeticAxiomCoreChecks
import Research.ArithmeticAxiomExtensions
import Research.Published

/-!
# Check the trusted axiom dependencies of the principal results

Keep the endpoints explicit here. scripts/audit_all.py additionally discovers
and audits every declaration in every research module, so internal lemmas need
no manually maintained list. Both checks reject sorryAx and all other axioms
outside Lean's standard three. Explicit theorem hypotheses still matter:
the fixed-core endpoint assumes consistency, and the extension endpoint has
additional interface and arithmetic obligations.
-/

open VibeMath.Research

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := [
    ``peano_arithmetic_incomplete,
    ``ArithmeticBridge.independent_translation_of_consistent,
    ``ArithmeticCertificateInstance.correct,
    ``ArithmeticAxiomCoreChecks.environment_preserved,
    ``ArithmeticAxiomCoreChecks.original_endpoint,
    ``ArithmeticAxiomCore.independent_arithmetic,
    ``ArithmeticAxiomCore.incomplete,
    ``ArithmeticAxiomExtensions.independent_arithmetic,
    ``ArithmeticAxiomExtensions.incomplete,
    ``ExtensionBridge.independent_of_finite_base]
  for result in results do
    let axioms ← Lean.collectAxioms result
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{result} uses an unapproved axiom: {axiomName}"
  Lean.logInfo m!"Axiom audit passed for {results.length} principal results. Explicit theorem hypotheses remain."
