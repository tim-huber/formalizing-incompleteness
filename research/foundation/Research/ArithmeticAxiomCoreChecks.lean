import Research.ArithmeticAxiomCore
import Research.NativeArithmeticChecks

/-!
Regression boundary for the fixed arithmetic core. The manifest below is frozen
from the pre-refactor environment, deliberately independent of its constructor.
These checks pin the exact added objects and the endpoint's hypotheses.
Native checks are integration checks, not a general kernel correspondence proof.
-/

open Lean Lean4Lean FFL FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.ArithmeticAxiomCoreChecks

open Arithmetic.PeanoMinus FiniteCertificates

private def originalAxioms : List VObject :=
  [.const ``Nat.add_one ⟨0, EqualityRules.addOneType⟩,
    .const `VibeMath.ObjectArithmetic.ltTri ⟨0, LeanSyntax.formula Axiom.ltTri⟩,
    .const `VibeMath.ObjectArithmetic.ltTrans ⟨0, LeanSyntax.formula Axiom.ltTrans⟩,
    .const `VibeMath.ObjectArithmetic.ltIrrefl ⟨0, LeanSyntax.formula Axiom.ltIrrefl⟩,
    .const `VibeMath.ObjectArithmetic.distr ⟨0, LeanSyntax.formula Axiom.distr⟩,
    .const `VibeMath.ObjectArithmetic.mulLtMul ⟨0, LeanSyntax.formula Axiom.mulLtMul⟩,
    .const `VibeMath.ObjectArithmetic.mulComm ⟨0, LeanSyntax.formula Axiom.mulComm⟩,
    .const `VibeMath.ObjectArithmetic.mulAssoc ⟨0, LeanSyntax.formula Axiom.mulAssoc⟩,
    .const `VibeMath.ObjectArithmetic.mulOne ⟨0, LeanSyntax.formula Axiom.mulOne⟩,
    .const `VibeMath.ObjectArithmetic.mulZero ⟨0, LeanSyntax.formula Axiom.mulZero⟩,
    .const `VibeMath.ObjectArithmetic.addLtAdd ⟨0, LeanSyntax.formula Axiom.addLtAdd⟩,
    .const `VibeMath.ObjectArithmetic.oneLeOfZeroLt ⟨0, LeanSyntax.formula Axiom.oneLeOfZeroLt⟩,
    .const `VibeMath.ObjectArithmetic.zeroLtOne ⟨0, LeanSyntax.formula Axiom.zeroLtOne⟩,
    .const `VibeMath.ObjectArithmetic.zeroLe ⟨0, LeanSyntax.formula Axiom.zeroLe⟩,
    .const `VibeMath.ObjectArithmetic.addEqOfLt ⟨0, LeanSyntax.formula Axiom.addEqOfLt⟩,
    .const `VibeMath.ObjectArithmetic.addComm ⟨0, LeanSyntax.formula Axiom.addComm⟩,
    .const `VibeMath.ObjectArithmetic.addAssoc ⟨0, LeanSyntax.formula Axiom.addAssoc⟩,
    .const `VibeMath.ObjectArithmetic.addZero ⟨0, LeanSyntax.formula Axiom.addZero⟩ ]

/-- Preserve the pre-refactor object data, including declaration order. -/
theorem environment_preserved :
    ArithmeticAxiomCore.objects = originalAxioms ++ ClassicalBase.objects := rfl

/-- The endpoint still needs only consistency of the original fixed environment. -/
theorem original_endpoint
    (consistent : ¬ LeanTarget.Provable (environment (originalAxioms ++ ClassicalBase.objects))
      LeanSyntax.falseExpr) :
    ∃ φ : ArithmeticSentence,
      (environment (originalAxioms ++ ClassicalBase.objects)).HasType 0 []
        (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ LeanTarget.Provable (environment (originalAxioms ++ ClassicalBase.objects)) (LeanSyntax.formula φ) ∧
      ¬ LeanTarget.Provable (environment (originalAxioms ++ ClassicalBase.objects))
        (LeanSyntax.notExpr (LeanSyntax.formula φ)) :=
  ArithmeticAxiomCore.independent_arithmetic consistent

run_elab Lean.Meta.withTransparency .all do
  let mut constants : Nat := 0
  let mut equations : Nat := 0
  let mut failures : Nat := 0
  for obj in VibeMath.Research.ArithmeticAxiomCore.objects do
    try
      match obj with
      | .const name ci =>
        constants := constants + 1
        let nativeName := if (`VibeMath.ObjectArithmetic).isPrefixOf name then
          name.replacePrefix `VibeMath.ObjectArithmetic `VibeMath.Research.NativeArithmeticChecks
          else name
        let info ← Lean.getConstInfo nativeName
        unless info.levelParams.length == ci.uvars do
          throwError "Universe count differs for {name}"
        let levels := (List.range ci.uvars).map (fun i => Lean.Level.param (.num `u i))
        let actual := info.type.instantiateLevelParams info.levelParams levels
        unless ← Lean.Meta.isDefEq actual (KernelChecks.nativeExpr ci.type) do
          throwError "Header mismatch for {name}"
        Lean.Meta.checkWithKernel (.letE `h (KernelChecks.nativeExpr ci.type) (.const nativeName levels) (.bvar 0) false)
      | .defeq eq =>
        equations := equations + 1
        let lhs := KernelChecks.nativeExpr eq.lhs
        let rhs := KernelChecks.nativeExpr eq.rhs
        let ty := KernelChecks.nativeExpr eq.type
        Lean.Meta.check lhs
        Lean.Meta.check rhs
        unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType lhs) ty do
          throwError "Equation lhs type mismatch: {lhs}"
        unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType rhs) ty do
          throwError "Equation rhs type mismatch: {rhs}"
        let expected ← Lean.Meta.mkEq lhs rhs
        let reflProof ← Lean.Meta.mkEqRefl lhs
        Lean.Meta.checkWithKernel (.letE `h expected reflProof (.bvar 0) false)
    catch ex =>
      failures := failures + 1
      logInfo m!"FAIL: {ex.toMessageData}"
  logInfo m!"Native environment integration: {constants} headers, {equations} equations, {failures} failures"
  unless failures == 0 do throwError "Native integration check failed"

end VibeMath.Research.ArithmeticAxiomCoreChecks
