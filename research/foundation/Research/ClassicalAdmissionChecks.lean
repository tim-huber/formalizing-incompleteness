import Research.ClassicalAxioms

/-! Native metadata and header checks for the classical prerequisites. -/

open Lean Lean4Lean

namespace VibeMath.Research.ClassicalAdmissionChecks

open ClassicalAdmission DeclarationPolicy

run_elab do
  for (name, ctor, params, fields, universes) in
      [(``Iff, ``Iff.intro, 2, 2, 0), (``Nonempty, ``Nonempty.intro, 1, 1, 1),
       (``Subtype, ``Subtype.mk, 2, 2, 1)] do
    let ni ← getConstInfoInduct name
    unless ni.numParams == params && ni.numIndices == 0 &&
        ni.levelParams.length == universes && ni.all == [name] && ni.ctors == [ctor] &&
        ni.numNested == 0 && !ni.isRec && !ni.isUnsafe && !ni.isReflexive do
      throwError "Unexpected native inductive metadata for {name}"
    let ri ← getConstInfoRec (name ++ `rec)
    unless ri.all == [name] && ri.numParams == params && ri.numIndices == 0 &&
        ri.numMotives == 1 && ri.numMinors == 1 && !ri.k && !ri.isUnsafe &&
        ri.rules.map (fun r => (r.ctor, r.nfields)) == [(ctor, fields)] do
      throwError "Unexpected native recursor metadata for {name}"
  for (name, expected) in
      [(``Iff, iffConstant), (``Iff.intro, iffIntroConstant), (``Iff.rec, iffRecConstant),
       (``Nonempty, nonemptyConstant), (``Nonempty.intro, nonemptyIntroConstant),
       (``Nonempty.rec, nonemptyRecConstant), (``Subtype, subtypeConstant),
       (``Subtype.mk, subtypeMkConstant), (``Subtype.rec, subtypeRecConstant)] do
    let ci ← getConstInfo name
    let actual ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless ci.levelParams.length == expected.uvars && decide (actual = expected.type) do
      throwError "Native signature differs for {name}"
  for (name, expected) in
      [(``Iff.rec, iffEquation.rhs), (``Nonempty.rec, nonemptyEquation.rhs),
       (``Subtype.rec, subtypeEquation.rhs.instL [.param 1, .param 0])] do
    let ri ← getConstInfoRec name
    let [rule] := ri.rules | throwError "Expected exactly one rule for {name}"
    let actual ← Lean4Lean.Meta.ofExpr ri.levelParams {} rule.rhs
    unless decide (actual = expected) do
      throwError "Native reduction rule differs for {name}"
  for expected in [propExtAxiom, choiceAxiom, quotSoundAxiom] do
    let .axiomInfo ci ← getConstInfo expected.name | throwError "Expected an axiom: {expected.name}"
    let actual ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless !ci.isUnsafe && ci.levelParams.length == expected.uvars && decide (actual = expected.type) do
      throwError "Native safe axiom differs from the exact whitelist: {expected.name}"
  logInfo "Iff/Nonempty/Subtype metadata and rules, and all three exact standard axioms agree with native Lean."

end VibeMath.Research.ClassicalAdmissionChecks
