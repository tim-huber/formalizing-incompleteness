import Research.NatLeAdmission

/-! Native metadata and reduction-rule checks for the concrete Nat.le package. -/

open Lean Lean4Lean

namespace VibeMath.Research.NatLeAdmissionChecks

open NatLeAdmission

run_elab do
  let ni ← getConstInfoInduct ``Nat.le
  unless ni.levelParams.isEmpty && ni.numParams == 1 && ni.numIndices == 1 &&
      ni.all == [``Nat.le] && ni.ctors == [``Nat.le.refl, ``Nat.le.step] &&
      ni.numNested == 0 && ni.isRec && !ni.isUnsafe && !ni.isReflexive do
    throwError "The native Nat.le inductive shape differs from the concrete package"
  for (name, expected) in [(``Nat.le, leConstant), (``Nat.le.refl, reflConstant),
      (``Nat.le.step, stepConstant), (``Nat.le.rec, recConstant)] do
    let ci ← getConstInfo name
    let actual ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless ci.levelParams.length == expected.uvars && decide (actual = expected.type) do
      throwError "The native constant {name} differs from the concrete Nat.le package"
  let ri ← getConstInfoRec ``Nat.le.rec
  unless ri.all == [``Nat.le] && ri.levelParams.isEmpty &&
      ri.numParams == 1 && ri.numIndices == 1 && ri.numMotives == 1 &&
      ri.numMinors == 2 && !ri.k && !ri.isUnsafe do
    throwError "The native Nat.le recursor metadata differs from the concrete package"
  let [rr, sr] := ri.rules | throwError "Expected exactly two Nat.le recursor rules"
  unless rr.ctor == ``Nat.le.refl && rr.nfields == 0 &&
      sr.ctor == ``Nat.le.step && sr.nfields == 2 do
    throwError "The native Nat.le recursor fields differ from the concrete package"
  let rrhs ← Lean4Lean.Meta.ofExpr ri.levelParams {} rr.rhs
  let srhs ← Lean4Lean.Meta.ofExpr ri.levelParams {} sr.rhs
  unless decide (rrhs = reflEquation.rhs) && decide (srhs = stepEquation.rhs) do
    throwError "The native Nat.le recursor equations differ from the concrete package"
  Lean.logInfo "Nat.le metadata, four signatures, and both reduction rules agree with native Lean."

end VibeMath.Research.NatLeAdmissionChecks
