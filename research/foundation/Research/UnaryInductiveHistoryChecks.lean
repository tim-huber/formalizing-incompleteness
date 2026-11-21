import Research.ArithmeticAxiomExtensions

/-!
# A recursive declaration and a definition using its recursor

This history starts from the actual arithmetic base. The second declaration
uses the first declaration's dependent recursor at a successor input. Numerical proof certificates exist by completeness of the checker.
-/

open Lean4Lean

namespace VibeMath.Research.UnaryInductiveHistoryChecks

open FiniteCertificates UnaryInductiveAdmission

private def names : Names :=
  ⟨`VibeMath.HistoryExample.Tally, `VibeMath.HistoryExample.Tally.zero,
    `VibeMath.HistoryExample.Tally.succ⟩

private def unaryObjects : List VObject :=
  [.defeq (succEquation names), .defeq (zeroEquation names),
    .const names.recName (recHeader names), .const names.succName (succHeader names),
    .const names.zeroName (zeroHeader names), .const names.typeName typeHeader] ++
      ArithmeticAxiomCore.objects

private theorem unary_added :
    addFinite ArithmeticAxiomCore.objects names = some unaryObjects := by decide

/-- A fresh recursive datatype extends the actual arithmetic base. -/
theorem unary_step : SafeAdmission.Step (environment ArithmeticAxiomCore.objects)
    (.induct (declaration names)) (environment unaryObjects) := by
  apply SafeAdmission.Step.unary
  rw [← addFinite_correct, unary_added]
  rfl

private def payload : VDefVal :=
  { name := `VibeMath.HistoryExample.foldSuccessor, uvars := 1,
    type := (succEquation names).type, value := (succEquation names).lhs }

private def finalObjects : List VObject :=
  .defeq payload.toDefEq :: .const payload.name payload.toVConstant :: unaryObjects

private theorem payload_header {env : VEnv}
    (t : env.constants names.typeName = some typeHeader)
    (z : env.constants names.zeroName = some (zeroHeader names))
    (s : env.constants names.succName = some (succHeader names)) :
    payload.toVConstant.WF env := ⟨_, by type_tac⟩

private theorem payload_body {env : VEnv}
    (t : env.constants names.typeName = some typeHeader)
    (z : env.constants names.zeroName = some (zeroHeader names))
    (s : env.constants names.succName = some (succHeader names))
    (r : env.constants names.recName = some (recHeader names)) :
    env.HasType payload.uvars [] payload.value payload.type := by type_tac

/-- The next definition uses the newly available dependent recursor. -/
theorem payload_step : SafeAdmission.Step (environment unaryObjects) (.def payload)
    (environment finalObjects) := by
  rw [show finalObjects = .defeq payload.toDefEq ::
    .const payload.name payload.toVConstant :: unaryObjects from rfl,
    FiniteAdmission.equation_environment]
  exact .definition (payload_header rfl rfl rfl) (payload_body rfl rfl rfl rfl)
    (FiniteAdmission.addConstant_fresh _ _ _ (by decide))

/-- Both declarations are checked in chronological order. -/
theorem history : SafeAdmission.History (environment ArithmeticAxiomCore.objects)
    [.induct (declaration names), .def payload] (environment finalObjects) :=
  .cons unary_step (.cons payload_step .nil)

/-- The recursive history has finite numerical certificates for the effective checker. -/
theorem certified_history : ∃ entries objects',
    entries.map Prod.fst = [.induct (declaration names), .def payload] ∧
    AdmissionHistory.run ArithmeticAxiomCore.objects entries = some objects' ∧
    environment objects' = environment finalObjects := AdmissionHistory.complete history

example : AdmissionHistory.advance ArithmeticAxiomCore.objects
    (.induct (declaration names), (.zero, 0, 0)) = some unaryObjects := by decide

-- Occupied names and collisions within a package cannot overwrite declarations.
example : AdmissionHistory.advance unaryObjects
    (.induct (declaration names), (.zero, 0, 0)) = none := by decide
example : addFinite [] { names with succName := names.zeroName } = none := by decide
example : addFinite [] { names with zeroName := names.recName } = none := by decide

-- Changing metadata or a constructor's type defeats exact schema recognition.
example : recognize { declaration names with nparams := 1 } = none := by decide
example : recognize { declaration names with uvars := 1 } = none := by decide
private def negativeConstructor : VInductDecl :=
  { uvars := 0
    nparams := 0
    types := [{ name := names.typeName
                uvars := 0
                type := typeHeader.type
                ctors := [
                  { name := names.zeroName, uvars := 0, type := (zeroHeader names).type },
                  { name := names.succName, uvars := 0,
                    type := .forallE (.forallE (carrier names) (carrier names))
                      (carrier names) }] }] }

example : recognize negativeConstructor = none := by decide

end VibeMath.Research.UnaryInductiveHistoryChecks
