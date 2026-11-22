import Research.RosserSentence

/-! Check the actual import closure and transitive axiom dependencies of the
Rosser proof. Run from the project root with `bash scripts/check.sh`. -/

open Lean VibeMath.Research.DerivedArithmeticExtensions

#print axioms rosserSentence_independent
#print axioms rosserSentence_meaning
#print axioms truthProofCode

run_elab do
  let env ← getEnv
  let modules := env.header.moduleNames
  -- A file outside this closure would otherwise escape the axiom audit.
  for path in ← (System.FilePath.mk "Research").walkDir do
    if path.extension == some "lean" then
      let name ← moduleNameOfFileName path none
      unless modules.contains name do
        throwError "Source module {name} is outside the named theorem's imports"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if (`Research).isPrefixOf modules[idx]! then
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "{name} depends on unapproved axiom {axiomName}"
        checked := checked + 1
  logInfo m!"Axiom audit passed for {checked} declarations in the Rosser proof's imports."
