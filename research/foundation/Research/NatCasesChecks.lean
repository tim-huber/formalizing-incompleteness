import Research.NatCasesReduction
import Research.KernelChecks

/-! Native kernel checks of the complete case-analysis equations, separate from
the modeled proofs and from the broader correspondence goal. -/

open Lean Lean4Lean

namespace VibeMath.Research.NatCasesChecks

run_elab do
  for eq in [NatCasesReduction.zeroEquation, NatCasesReduction.succEquation] do
    let lhs := KernelChecks.nativeExpr eq.lhs
    let rhs := KernelChecks.nativeExpr eq.rhs
    let ty := KernelChecks.nativeExpr eq.type
    for side in [lhs, rhs] do
      Meta.checkWithKernel (.letE `typed ty side (.bvar 0) false)
    let expected ← Meta.mkEq lhs rhs
    let proof ← Meta.mkEqRefl lhs
    Meta.checkWithKernel (.letE `reduction expected proof (.bvar 0) false)
  logInfo "Both complete Nat.casesOn computation equations pass the native kernel."

end VibeMath.Research.NatCasesChecks
