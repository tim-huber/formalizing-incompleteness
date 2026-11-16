import Research.ProductAdmission

/-! Compare the concrete product/unit recursor rules with the running Lean
kernel's declarations. These integration checks do not prove general inductive
admission or replace any core typing proof. -/

open Lean Lean4Lean

namespace VibeMath.Research.ProductAdmissionChecks

open ProductAdmission

run_elab do
  for (indName, ctorName, recName, parameters, fields, kRule) in
      [(``PUnit, ``PUnit.unit, ``PUnit.rec, 0, 0, false),
       (``PProd, ``PProd.mk, ``PProd.rec, 2, 2, false)] do
    let ni ← getConstInfoInduct indName
    unless ni.numParams == parameters && ni.numIndices == 0 && ni.all == [indName] &&
        ni.ctors == [ctorName] && ni.numNested == 0 && !ni.isRec &&
        !ni.isUnsafe && !ni.isReflexive do
      throwError "Unexpected native inductive shape for {indName}"
    let ri ← getConstInfoRec recName
    unless ri.all == [indName] && ri.numParams == parameters && ri.numIndices == 0 &&
        ri.numMotives == 1 && ri.numMinors == 1 && ri.k == kRule && !ri.isUnsafe do
      throwError "Unexpected native recursor metadata for {recName}"
    let [rule] := ri.rules | throwError "Expected one native recursor rule for {recName}"
    unless rule.ctor == ctorName && rule.nfields == fields do
      throwError "Unexpected constructor fields for {recName}"
  -- The vdefeq quotation chooses universe parameters by occurrence, whereas
  -- native recursors list their result universe first. Reindex explicitly.
  let ur ← getConstInfoRec ``PUnit.rec
  let pr ← getConstInfoRec ``PProd.rec
  let [urule] := ur.rules | throwError "Expected one PUnit rule"
  let [prule] := pr.rules | throwError "Expected one PProd rule"
  let urhs ← Lean4Lean.Meta.ofExpr ur.levelParams {} urule.rhs
  let prhs ← Lean4Lean.Meta.ofExpr pr.levelParams {} prule.rhs
  unless decide (urhs = unitEquation.rhs.instL [.param 1, .param 0]) do
    throwError "PUnit recursor equation differs from native Lean"
  unless decide (prhs = prodEquation.rhs.instL [.param 1, .param 2, .param 0]) do
    throwError "PProd recursor equation differs from native Lean"
  Lean.logInfo "PUnit/PProd inductive metadata and recursor right-hand sides agree with native Lean."

end VibeMath.Research.ProductAdmissionChecks
