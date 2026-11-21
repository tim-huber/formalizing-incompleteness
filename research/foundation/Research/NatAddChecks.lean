import Research.NatAddReduction
import Research.KernelChecks

/-! Native kernel checks of the two complete addition computation equations,
complementing their independent modeled derivations. -/

open Lean Lean4Lean

namespace VibeMath.Research.NatAddChecks

run_elab do
  for eq in [NatAddReduction.zeroEquation, NatAddReduction.succEquation] do
    let lhs := KernelChecks.nativeExpr eq.lhs
    let rhs := KernelChecks.nativeExpr eq.rhs
    let ty := KernelChecks.nativeExpr eq.type
    for side in [lhs, rhs] do
      Meta.checkWithKernel (.letE `typed ty side (.bvar 0) false)
    let expected ← Meta.mkEq lhs rhs
    let proof ← Meta.mkEqRefl lhs
    Meta.checkWithKernel (.letE `reduction expected proof (.bvar 0) false)
  logInfo "Both complete native addition computation equations pass the kernel."

end VibeMath.Research.NatAddChecks
