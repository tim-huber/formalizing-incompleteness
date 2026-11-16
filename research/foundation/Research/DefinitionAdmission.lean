import Research.FiniteAdmission

/-! Admit a supplied finite definition using explicit core proofs, then record
its exact finite output environment. -/

open Lean4Lean

namespace VibeMath.Research.DefinitionAdmission

open FiniteCertificates FiniteAdmission

/-- Prepend a definition's header and defining equation to the finite environment; typing and
freshness are separate obligations. -/
def output (objects : List VObject) (ci : VDefVal) : List VObject :=
  .defeq ci.toDefEq :: .const ci.name ci.toVConstant :: objects

theorem step (objects : List VObject) (ci : VDefVal)
    (ht : ci.toVConstant.WF (environment objects))
    (hv : (environment objects).HasType ci.uvars [] ci.value ci.type)
    (fresh : lookupConstant objects ci.name = none) :
    SafeAdmission.Step (environment objects) (.def ci) (environment (output objects ci)) := by
  unfold output
  rw [equation_environment]
  apply SafeAdmission.Step.definition ht hv
  rw [← addConstant_correct]
  simp [addConstant, fresh]

theorem ordered (objects : List VObject) (ci : VDefVal)
    (ho : (environment objects).Ordered)
    (ht : ci.toVConstant.WF (environment objects))
    (hv : (environment objects).HasType ci.uvars [] ci.value ci.type)
    (fresh : lookupConstant objects ci.name = none) :
    (environment (output objects ci)).Ordered := (step objects ci ht hv fresh).ordered ho

end VibeMath.Research.DefinitionAdmission
