import Research.WrapperAdmissionChecker
import Research.KernelChecks

/-!
# Wrapper admission integration checks

A native universe-polymorphic wrapper supplies an independent comparison for
all generated headers, inductive/constructor/recursor metadata, and the recursor
rule's right-hand side. The native kernel also checks the complete equation
and its type. Negative examples exercise recognition and freshness.
These finite checks complement the general theorems; they do not establish
correspondence for every native declaration or consistency of the extended core.
-/

open Lean Lean4Lean

namespace VibeMath.Research.WrapperAdmissionChecks

open WrapperAdmission FiniteCertificates

/-- A native instance of the schema, allowing both proposition and type fields. -/
inductive Sample (A : Sort u) : Sort (max 1 u) where
  /-- Store the sole field. -/
  | mk : A → Sample A

private def names : Names := ⟨``Sample, ``Sample.mk⟩

-- Successful admission actually constructs the package, without a typing oracle.
example : admit [] (declaration names) = some
    [.defeq (equation names), .const names.recName (recHeader names),
      .const names.ctorName (ctorHeader names), .const names.typeName typeHeader] := by
  decide

-- Each namespace slot is protected against overwrite.
example : admit [.const names.typeName typeHeader] (declaration names) = none := by decide
example : admit [.const names.ctorName typeHeader] (declaration names) = none := by decide
example : admit [.const names.recName typeHeader] (declaration names) = none := by decide

-- Internal collisions are also rejected, even when the base environment is empty.
example : admit [] (declaration ⟨`Collision, `Collision⟩) = none := by decide
example : admit [] (declaration ⟨`Collision, `Collision.rec⟩) = none := by decide

-- Matching names alone do not make a declaration admissible.
example : recognize { declaration names with nparams := 0 } = none := by decide
example : recognize { declaration names with uvars := 0 } = none := by decide
example : recognize { declaration names with types := [] } = none := by decide
example : recognize { declaration names with types := [
    { name := names.typeName, uvars := 1, type := typeHeader.type, ctors := [
      { name := names.ctorName, uvars := 1, type :=
        .forallE (.sort (.param 0))
          (.forallE (carrier names (.param 0) (.bvar 0))
            (carrier names (.param 0) (.bvar 1))) }] }] } = none := by decide

run_elab do
  let n := names
  for (name, header) in
      [(n.typeName, typeHeader), (n.ctorName, ctorHeader n), (n.recName, recHeader n)] do
    let ci ← getConstInfo name
    let ty ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless ci.levelParams.length == header.uvars && decide (ty = header.type) do
      throwError "Generated wrapper header differs from native Lean: {name}"
  let ni ← getConstInfoInduct n.typeName
  unless ni.numParams == 1 && ni.numIndices == 0 && ni.all == [n.typeName] &&
      ni.ctors == [n.ctorName] && ni.numNested == 0 && !ni.isRec &&
      !ni.isUnsafe && !ni.isReflexive do
    throwError "Unexpected native wrapper inductive metadata"
  let ci ← getConstInfoCtor n.ctorName
  unless ci.induct == n.typeName && ci.cidx == 0 && ci.numParams == 1 &&
      ci.numFields == 1 && !ci.isUnsafe do
    throwError "Unexpected native wrapper constructor metadata"
  let ri ← getConstInfoRec n.recName
  unless ri.all == [n.typeName] && ri.numParams == 1 && ri.numIndices == 0 &&
      ri.numMotives == 1 && ri.numMinors == 1 && !ri.k && !ri.isUnsafe do
    throwError "Unexpected native wrapper recursor metadata"
  let [rule] := ri.rules | throwError "Expected exactly one wrapper recursor rule"
  unless rule.ctor == n.ctorName && rule.nfields == 1 do
    throwError "Unexpected wrapper recursor rule"
  let rhs ← Lean4Lean.Meta.ofExpr ri.levelParams {} rule.rhs
  unless decide (rhs = (equation n).rhs) do
    throwError "Generated wrapper recursor right-hand side differs from native Lean"
  let eq := equation n
  let lhs := KernelChecks.nativeExpr eq.lhs
  let rhs := KernelChecks.nativeExpr eq.rhs
  let ty := KernelChecks.nativeExpr eq.type
  for side in [lhs, rhs] do
    Meta.checkWithKernel (.letE `typed ty side (.bvar 0) false)
  let expected ← Meta.mkEq lhs rhs
  let proof ← Meta.mkEqRefl lhs
  Meta.checkWithKernel (.letE `reduction expected proof (.bvar 0) false)
  logInfo "Wrapper: 3 headers, metadata, and reduction RHS match; native kernel checks the equation."

end VibeMath.Research.WrapperAdmissionChecks
