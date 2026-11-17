import Research.ArithmeticAxiomExtensions

/-!
# A wrapper declaration followed by a definition using it

The example extends the actual arithmetic base, introduces a fresh polymorphic
wrapper, and defines a value storing `Nat.zero`. Both steps have a finite checked
history. The existence of numerical certificates follows from completeness of
the extended history checker, not a new certificate oracle.
-/

open Lean4Lean

namespace VibeMath.Research.WrapperHistoryChecks

open FiniteCertificates WrapperAdmission

private def names : Names := ⟨`VibeMath.HistoryExample.Box, `VibeMath.HistoryExample.Box.mk⟩

private def wrapperObjects : List VObject :=
  [.defeq (equation names), .const names.recName (recHeader names),
    .const names.ctorName (ctorHeader names), .const names.typeName typeHeader] ++
      ArithmeticAxiomCore.objects

private theorem wrapper_added :
    addFinite ArithmeticAxiomCore.objects names = some wrapperObjects := by decide

/-- A real inductive-history step over the complete arithmetic base. -/
theorem wrapper_step : SafeAdmission.Step (environment ArithmeticAxiomCore.objects)
    (.induct (declaration names)) (environment wrapperObjects) := by
  apply SafeAdmission.Step.wrapper
  rw [← addFinite_correct, wrapper_added]
  rfl

private def payload : VDefVal :=
  { name := `VibeMath.HistoryExample.boxedZero, uvars := 0,
    type := carrier names (.succ .zero) (.const ``Nat []),
    value := construct names (.succ .zero) (.const ``Nat []) (.const ``Nat.zero []) }

private def finalObjects : List VObject :=
  .defeq payload.toDefEq :: .const payload.name payload.toVConstant :: wrapperObjects

private theorem payload_header {env : VEnv}
    (box : env.constants names.typeName = some typeHeader)
    (nat : env.constants ``Nat = some ⟨0, .sort (.succ .zero)⟩) :
    payload.toVConstant.WF env := ⟨_, by type_tac⟩

private theorem payload_body {env : VEnv}
    (ctor : env.constants names.ctorName = some (ctorHeader names))
    (nat : env.constants ``Nat = some ⟨0, .sort (.succ .zero)⟩)
    (zero : env.constants ``Nat.zero = some ⟨0, .const ``Nat []⟩) :
    env.HasType payload.uvars [] payload.value payload.type := by type_tac

/-- A later definition may construct values of the newly admitted inductive type. -/
theorem payload_step : SafeAdmission.Step (environment wrapperObjects) (.def payload)
    (environment finalObjects) := by
  rw [show finalObjects = .defeq payload.toDefEq ::
    .const payload.name payload.toVConstant :: wrapperObjects from rfl,
    FiniteAdmission.equation_environment]
  exact .definition
    (payload_header rfl (wrapper_step.monotone.constants ArithmeticAxiomCore.signature.nat))
    (payload_body rfl (wrapper_step.monotone.constants ArithmeticAxiomCore.signature.nat)
      (wrapper_step.monotone.constants ArithmeticAxiomCore.signature.zero))
    (FiniteAdmission.addConstant_fresh _ _ _ (by decide))

/-- The inductive declaration is available before the definition that uses it. -/
theorem history : SafeAdmission.History (environment ArithmeticAxiomCore.objects)
    [.induct (declaration names), .def payload] (environment finalObjects) :=
  .cons wrapper_step (.cons payload_step .nil)

/-- The full history has accepted finite certificates, including the definition's
header and body traces in the environment containing the wrapper. -/
theorem certified_history : ∃ entries objects',
    entries.map Prod.fst = [.induct (declaration names), .def payload] ∧
    AdmissionHistory.run ArithmeticAxiomCore.objects entries = some objects' ∧
    environment objects' = environment finalObjects := AdmissionHistory.complete history

-- The fixed trivial certificate suffices for the generated inductive package;
-- typing of that package is proved by its generator, not supplied by this code.
example : AdmissionHistory.advance ArithmeticAxiomCore.objects
    (.induct (declaration names), (.zero, 0, 0)) = some wrapperObjects := by decide

-- Reusing the exact same declaration cannot overwrite its first installation.
example : AdmissionHistory.advance wrapperObjects
    (.induct (declaration names), (.zero, 0, 0)) = none := by decide

end VibeMath.Research.WrapperHistoryChecks
