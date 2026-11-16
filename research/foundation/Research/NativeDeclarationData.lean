import Lean4Lean.Theory.Meta
import Lean4Lean.Theory.VDecl

/-!
Export a native safe definition as literal core syntax. The elaborator supplies
only data: admission still requires separate core proofs of the header and
body. Its output is not a theorem or a trusted typechecking certificate.
Projections use their named native functions when available. While exporting
that projection function itself, expand through casesOn to avoid self-reference.
Natural-number notation that reduces to a native literal is lowered to that
literal before core syntax conversion. Every expansion is checked for native
definitional equality before quotation. Theorem export supplies the same data
for opaque admission. Its projections expand directly through the primitive
recursor, avoiding cycles between a projection theorem and generated casesOn.
-/

open Lean Lean4Lean

namespace VibeMath.Research.NativeDeclarationData

deriving instance ToExpr for VConstVal
deriving instance ToExpr for VDefVal

-- Adapted from Lean4Lean.Meta.expandProj: use binder names (not internal
-- metavariable ids), and finish delayed constraints in the same TermElabM
-- session before returning syntax.
private def expandProjection (structName : Name) (idx : Nat) (e : Expr)
    (directRecursor : Bool := false) : MetaM Expr := do
  let ival ← getConstInfoInduct structName
  let [ctor] := ival.ctors | throwError "Expected a structure projection"
  let ctorInfo ← getConstInfoCtor ctor
  unless idx < ctorInfo.numFields do throwError "Invalid projection index"
  let args : Array (TSyntax `term) ← (Array.range ctorInfo.numFields).mapM fun _ => do
    `($(mkIdent (← Elab.Term.mkFreshBinderName)):ident)
  let binders ← args.mapM fun x => `(Lean.Parser.Term.funBinder| $x)
  let casesOn := mkCIdent (mkCasesOnName structName)
  Elab.Term.TermElabM.run' do
    let stx ← if directRecursor then do
        let recursor := mkCIdent (structName ++ `rec)
        `($recursor:ident (fun $binders* => $(args[idx]!)) $(← e.toSyntax))
      else
        `($casesOn:ident $(← e.toSyntax) fun $binders* => $(args[idx]!))
    let result ← Elab.Term.elabTerm stx (← Meta.inferType (.proj structName idx e))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars result

private def projectionExpression (current : Name) (structName : Name) (idx : Nat) (e : Expr)
    (directRecursor : Bool) : MetaM Expr := do
  if directRecursor then
    return ← expandProjection structName idx e true
  let fields := getStructureFields (← getEnv) structName
  if h : idx < fields.size then
    if let some name := getProjFnForField? (← getEnv) structName fields[idx] then
      if name != current then
        return ← Meta.mkProjection e fields[idx]
  expandProjection structName idx e

private partial def expandNative (current : Name) (directRecursor : Bool) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun
    | .mdata _ e => return .visit e
    | .proj s i e => return .visit (← projectionExpression current s i e directRecursor)
    | e@(.mvar _) => return .continue (← instantiateMVars e)
    | e => do
      if e.isAppOf ``OfNat.ofNat then
        let value ← Meta.whnf e
        if let .lit (.natVal _) := value then
          return .visit value
      return .continue)

private def exportExpression (current : Name) (levelParams : List Name) (e : Expr)
    (directRecursor : Bool := false) : MetaM VExpr := do
  let expanded ← expandNative current directRecursor e
  if expanded.hasSorry || expanded.hasMVar then
    throwError "Native export left an incomplete expression"
  unless ← Meta.isDefEq expanded e do
    throwError "Native expansion changed the expression"
  Lean4Lean.Meta.ofExpr levelParams {} expanded

/-- Quote a native constant's universe count and type as a core header; no admission or correctness
certificate is produced. -/
syntax "nativeConstant% " ident : term
/-- Export a native safe definition as core header/body data, checking projection and literal
expansions for native definitional equality. -/
syntax "nativeDefinition% " ident : term
/-- Export a native theorem's header and proof body as core data for a separate opaque-admission
proof. -/
syntax "nativeTheorem% " ident : term

elab_rules : term
  | `(nativeConstant% $name:ident) => do
    let ci ← getConstInfo name.getId
    let ty ← exportExpression ci.name ci.levelParams ci.type
    return toExpr (⟨ci.levelParams.length, ty⟩ : VConstant)
  | `(nativeDefinition% $name:ident) => do
    let ci ← getConstInfoDefn name.getId
    unless ci.safety == .safe do
      throwError "Only safe native definitions may be exported"
    let ty ← exportExpression ci.name ci.levelParams ci.type
    let value ← exportExpression ci.name ci.levelParams ci.value
    return toExpr ({ name := ci.name, uvars := ci.levelParams.length, type := ty, value } : VDefVal)
  | `(nativeTheorem% $name:ident) => do
    let .thmInfo ci ← getConstInfo name.getId | throwError "Expected a native theorem"
    let ty ← exportExpression ci.name ci.levelParams ci.type true
    let value ← exportExpression ci.name ci.levelParams ci.value true
    return toExpr ({ name := ci.name, uvars := ci.levelParams.length, type := ty, value } : VDefVal)

end VibeMath.Research.NativeDeclarationData
