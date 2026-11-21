import Research.SafeAdmission
import Research.NatAdmission
import Research.KernelChecks

/-!
# Native checks for generated recursive unary inductives

The generated package specializes exactly to the existing concrete Nat package.
A separately declared native inductive checks arbitrary-name generation, metadata,
and both complete computation equations. These checks do not replace the core
typing proof or establish general native correspondence or consistency.
-/

open Lean Lean4Lean

namespace VibeMath.Research.UnaryInductiveChecks

open UnaryInductiveAdmission

/-- A fresh recursive unary type, independent of the generator's core syntax. -/
inductive Sample where
  /-- The base constructor. -/
  | zero
  /-- The constructor with one recursive field. -/
  | succ : Sample → Sample

private def natNames : Names := ⟨``Nat, ``Nat.zero, ``Nat.succ⟩
private def sampleNames : Names := ⟨``Sample, ``Sample.zero, ``Sample.succ⟩

-- Specialization preserves the complete earlier declaration and both equations.
example : declaration natNames = NatAdmission.declaration := rfl
example : recHeader natNames = NatAdmission.recConstant := rfl
example : zeroEquation natNames = NatAdmission.zeroEquation := rfl
example : succEquation natNames = NatAdmission.succEquation := rfl
example (env : VEnv) : add env natNames = NatAdmission.add env := rfl

/-- The earlier concrete Nat package is an instance of the supported recursive rule. -/
theorem nat_step {env env' : VEnv} (h : NatAdmission.add env = some env') :
    SafeAdmission.Step env (.induct NatAdmission.declaration) env' :=
  .unary (n := natNames) h

run_elab do
  let n := sampleNames
  for (name, header) in (package n).headers do
    let ci ← getConstInfo name
    let ty ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless ci.levelParams.length == header.uvars && decide (ty = header.type) do
      throwError "Generated unary-inductive header differs from native Lean: {name}"
  let ni ← getConstInfoInduct n.typeName
  unless ni.levelParams.isEmpty && ni.numParams == 0 && ni.numIndices == 0 &&
      ni.all == [n.typeName] && ni.ctors == [n.zeroName, n.succName] &&
      ni.numNested == 0 && ni.isRec && !ni.isUnsafe && !ni.isReflexive do
    throwError "Unexpected native unary-inductive metadata"
  let ri ← getConstInfoRec n.recName
  unless ri.all == [n.typeName] && ri.numParams == 0 && ri.numIndices == 0 &&
      ri.numMotives == 1 && ri.numMinors == 2 && !ri.k && !ri.isUnsafe do
    throwError "Unexpected native unary-inductive recursor metadata"
  let [zr, sr] := ri.rules | throwError "Expected exactly two unary-inductive reduction rules"
  unless zr.ctor == n.zeroName && zr.nfields == 0 &&
      sr.ctor == n.succName && sr.nfields == 1 do
    throwError "Unexpected native unary-inductive constructor fields"
  for (rule, eq) in [(zr, zeroEquation n), (sr, succEquation n)] do
    let rhs ← Lean4Lean.Meta.ofExpr ri.levelParams {} rule.rhs
    unless decide (rhs = eq.rhs) do
      throwError "Generated recursive reduction RHS differs from native Lean"
    let lhs := KernelChecks.nativeExpr eq.lhs
    let rhs := KernelChecks.nativeExpr eq.rhs
    let ty := KernelChecks.nativeExpr eq.type
    for side in [lhs, rhs] do
      Meta.checkWithKernel (.letE `typed ty side (.bvar 0) false)
    let expected ← Meta.mkEq lhs rhs
    let proof ← Meta.mkEqRefl lhs
    Meta.checkWithKernel (.letE `reduction expected proof (.bvar 0) false)
  logInfo "Unary inductive: 4 headers and metadata match; both recursive equations pass the native kernel."

end VibeMath.Research.UnaryInductiveChecks
