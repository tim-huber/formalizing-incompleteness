import Research.NatAdmission

/-!
Integration checks of the concrete natural-number package against the running
Lean environment, including both recursor reduction right-hand sides. These
checks do not stand in for a general inductive-admission correctness theorem.
-/

open Lean Lean4Lean

namespace VibeMath.Research.NatAdmissionChecks

open NatAdmission

run_elab do
  let ni ← getConstInfoInduct ``Nat
  unless ni.levelParams.isEmpty && ni.numParams == 0 && ni.numIndices == 0 &&
      ni.all == [``Nat] && ni.ctors == [``Nat.zero, ``Nat.succ] && ni.numNested == 0 &&
      ni.isRec && !ni.isUnsafe && !ni.isReflexive do
    throwError "The native Nat inductive shape differs from the concrete package"
  for (name, expected) in [(``Nat, natConstant), (``Nat.zero, zeroConstant),
      (``Nat.succ, succConstant), (``Nat.rec, recConstant)] do
    let ci ← getConstInfo name
    let actual ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless ci.levelParams.length == expected.uvars && decide (actual = expected.type) do
      throwError "The native constant {name} differs from the concrete Nat package"
  let ri ← getConstInfoRec ``Nat.rec
  unless ri.all == [``Nat] && ri.numParams == 0 && ri.numIndices == 0 &&
      ri.numMotives == 1 && ri.numMinors == 2 && !ri.k && !ri.isUnsafe do
    throwError "The native Nat recursor metadata differs from the concrete package"
  let [zr, sr] := ri.rules | throwError "Expected exactly two Nat recursor reduction rules"
  unless zr.ctor == ``Nat.zero && zr.nfields == 0 && sr.ctor == ``Nat.succ && sr.nfields == 1 do
    throwError "The native Nat recursor constructor fields differ from the concrete package"
  let zrhs ← Lean4Lean.Meta.ofExpr ri.levelParams {} zr.rhs
  let srhs ← Lean4Lean.Meta.ofExpr ri.levelParams {} sr.rhs
  unless decide (zrhs = zeroEquation.rhs) && decide (srhs = succEquation.rhs) do
    throwError "The native Nat recursor equations differ from the concrete package"
  Lean.logInfo "Nat inductive metadata, four signatures, and both reduction rules agree with native Lean."

end VibeMath.Research.NatAdmissionChecks
