import Research.LogicalAdmission

/-! Compare the six concrete logical packages with native inductive metadata
and constructor reduction right-hand sides. General admission is separate. -/

open Lean Lean4Lean

namespace VibeMath.Research.LogicalAdmissionChecks

open LogicalAdmission

run_elab do
  for (name, params, indices, universes, constructors, kRule) in
      [(``Eq, 2, 1, 1, [(``Eq.refl, 0)], true),
       (``True, 0, 0, 0, [(``True.intro, 0)], true),
       (``False, 0, 0, 0, [], false),
       (``And, 2, 0, 0, [(``And.intro, 2)], false),
       (``Or, 2, 0, 0, [(``Or.inl, 1), (``Or.inr, 1)], false),
       (``Exists, 2, 0, 1, [(``Exists.intro, 2)], false)] do
    let ni ← getConstInfoInduct name
    unless ni.numParams == params && ni.numIndices == indices &&
        ni.levelParams.length == universes && ni.all == [name] &&
        ni.ctors == constructors.map Prod.fst && ni.numNested == 0 &&
        !ni.isRec && !ni.isUnsafe && !ni.isReflexive do
      throwError "Unexpected native inductive shape for {name}"
    let ri ← getConstInfoRec (name ++ `rec)
    unless ri.all == [name] && ri.numParams == params && ri.numIndices == indices &&
        ri.numMotives == 1 && ri.numMinors == constructors.length &&
        ri.k == kRule && !ri.isUnsafe &&
        ri.rules.map (fun r => (r.ctor, r.nfields)) == constructors do
      throwError "Unexpected native recursor metadata for {name}"
  for (name, expected) in
      [(``Eq, eqConstant), (``Eq.refl, eqReflConstant), (``Eq.rec, eqRecConstant),
       (``True, trueConstant), (``True.intro, trueIntroConstant), (``True.rec, trueRecConstant),
       (``False, falseConstant), (``False.rec, falseRecConstant),
       (``And, andConstant), (``And.intro, andIntroConstant), (``And.rec, andRecConstant),
       (``Or, orConstant), (``Or.inl, orLeftConstant), (``Or.inr, orRightConstant),
       (``Or.rec, orRecConstant), (``Exists, existsConstant),
       (``Exists.intro, existsIntroConstant), (``Exists.rec, existsRecConstant)] do
    let ci ← getConstInfo name
    let actual ← Lean4Lean.Meta.ofExpr ci.levelParams {} ci.type
    unless ci.levelParams.length == expected.uvars && decide (actual = expected.type) do
      throwError "Native signature differs for {name}"
  for (name, equations) in
      [(``Eq.rec, [eqEquation.rhs.instL [.param 1, .param 0]]),
       (``True.rec, [trueEquation.rhs]), (``False.rec, []),
       (``And.rec, [andEquation.rhs]),
       (``Or.rec, [orLeftEquation.rhs, orRightEquation.rhs]),
       (``Exists.rec, [existsEquation.rhs])] do
    let ri ← getConstInfoRec name
    let actual ← ri.rules.mapM (fun rule => Lean4Lean.Meta.ofExpr ri.levelParams {} rule.rhs)
    unless decide (actual = equations) do
      throwError "Native recursor equations differ for {name}"
  logInfo "Six logical inductives, eighteen signatures, and six reduction rules agree with native Lean."

end VibeMath.Research.LogicalAdmissionChecks
