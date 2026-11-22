import Research.FiniteAdmission

/-! Exact-whitelist axiom admission with a checked header and a fresh name. -/

open Lean4Lean

namespace VibeMath.Research.AxiomAdmission

open FiniteCertificates

/-- Prepend the axiom's constant header without adding a defining equation; policy and
well-typedness are separate obligations. -/
def output (objects : List VObject) (ci : VConstVal) : List VObject :=
  .const ci.name ci.toVConstant :: objects

theorem step (objects : List VObject) (ci : VConstVal)
    (allowed : DeclarationPolicy.AllowedAxiom ci)
    (header : ci.toVConstant.WF (environment objects))
    (fresh : lookupConstant objects ci.name = none) :
    SafeAdmission.Step (environment objects) (.axiom ci) (environment (output objects ci)) :=
  .admitAxiom allowed header (FiniteAdmission.addConstant_fresh objects ci.name ci.toVConstant fresh)

end VibeMath.Research.AxiomAdmission
