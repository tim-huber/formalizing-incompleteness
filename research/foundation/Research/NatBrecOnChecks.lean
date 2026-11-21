import Research.NatBrecOnReduction
import Research.KernelChecks

/-! Native kernel checks for both complete course-of-values computation equations.
These finite checks complement the separate modeled derivations; they are not
a general correspondence theorem for the entire Lean theory. -/

open Lean Lean4Lean

namespace VibeMath.Research.NatBrecOnChecks

run_elab do
  for eq in [NatBrecOnReduction.zeroEquation, NatBrecOnReduction.succEquation] do
    let lhs := KernelChecks.nativeExpr eq.lhs
    let rhs := KernelChecks.nativeExpr eq.rhs
    let ty := KernelChecks.nativeExpr eq.type
    for side in [lhs, rhs] do
      Meta.checkWithKernel (.letE `typed ty side (.bvar 0) false)
    let expected ← Meta.mkEq lhs rhs
    let proof ← Meta.mkEqRefl lhs
    Meta.checkWithKernel (.letE `reduction expected proof (.bvar 0) false)
  logInfo "Both complete Nat.brecOn computation equations pass the native kernel."

end VibeMath.Research.NatBrecOnChecks
