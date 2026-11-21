import Research.NatMulReduction
import Research.KernelChecks

/-! Native kernel checks of the two complete multiplication computation equations,
complementing their independent modeled derivations. -/

open Lean Lean4Lean

namespace VibeMath.Research.NatMulChecks

run_elab do
  for eq in [NatMulReduction.zeroEquation, NatMulReduction.succEquation] do
    let lhs := KernelChecks.nativeExpr eq.lhs
    let rhs := KernelChecks.nativeExpr eq.rhs
    let ty := KernelChecks.nativeExpr eq.type
    for side in [lhs, rhs] do
      Meta.checkWithKernel (.letE `typed ty side (.bvar 0) false)
    let expected ← Meta.mkEq lhs rhs
    let proof ← Meta.mkEqRefl lhs
    Meta.checkWithKernel (.letE `reduction expected proof (.bvar 0) false)
  logInfo "Both complete native multiplication computation equations pass the kernel."

end VibeMath.Research.NatMulChecks
