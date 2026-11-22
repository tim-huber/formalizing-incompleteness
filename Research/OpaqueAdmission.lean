import Research.FiniteAdmission

/-! Opaque admission requires a checked body but stores no unfolding equation. -/

open Lean4Lean

namespace VibeMath.Research.OpaqueAdmission

open FiniteCertificates

/-- Prepend an opaque declaration's header only; its checked body is not added as a reduction
equation. -/
def output (objects : List VObject) (ci : VDefVal) : List VObject :=
  .const ci.name ci.toVConstant :: objects

theorem step (objects : List VObject) (ci : VDefVal)
    (ht : ci.toVConstant.WF (environment objects))
    (hv : (environment objects).HasType ci.uvars [] ci.value ci.type)
    (fresh : lookupConstant objects ci.name = none) :
    SafeAdmission.Step (environment objects) (.opaque ci) (environment (output objects ci)) :=
  .admitOpaque ht hv (FiniteAdmission.addConstant_fresh objects ci.name ci.toVConstant fresh)

end VibeMath.Research.OpaqueAdmission
