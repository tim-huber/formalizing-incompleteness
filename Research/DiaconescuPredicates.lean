import Research.DiaconescuPrelude

/-! If p holds, the two predicates used in Diaconescu's construction coincide.
The core proof explicitly checks the beta conversions in funext's dependent
function family as well as the pointwise propositional equality. -/

open Lean4Lean

namespace VibeMath.Research.DiaconescuPredicates

open NativeDeclarationData LogicalAdmission ClassicalAdmission BetaTyping

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem predicates_equal (p : Prop) (hp : p) :
    (fun x : Prop => x = True ∨ p) = (fun x : Prop => x = False ∨ p) :=
  @funext Prop (fun _ => Prop) (fun x => x = True ∨ p) (fun x => x = False ∨ p)
    (fun _ => propext (Iff.intro (fun _ => Or.inr hp) (fun _ => Or.inr hp)))

/-- Core declaration data exported from `VibeMath.Research.DiaconescuPredicates.predicates_equal`.
Its header and body require separate admission proofs. -/
def declaration : VDefVal := nativeTheorem% VibeMath.Research.DiaconescuPredicates.predicates_equal

/-- Universe level one, the successor of the proposition universe. -/
def one : VLevel := .succ .zero
/-- The core expression for `Prop`. -/
def prop : VExpr := .sort .zero
/-- The constant `Prop`-valued family over propositions, used to instantiate dependent function
extensionality. -/
def family : VExpr := .lam prop prop
/-- The core type `Prop → Prop` of the two Diaconescu predicates. -/
def predicateType : VExpr := .forallE prop prop
/-- The dependent function-space expression for the constant proposition family. -/
def familyType : VExpr := FunctionSpace.function prop family

/-- Equality of propositions, instantiated at the universe of `Prop`. -/
def eqProp (a b : VExpr) : VExpr := EqualityRules.eqApp one prop a b
/-- Construct the core disjunction of two propositions. -/
def disj (a b : VExpr) : VExpr := LeanSyntax.binary ``Or a b
/-- The predicate `fun x : Prop => x = marker ∨ p`, with free variables lifted under the lambda. -/
def predicate (marker p : VExpr) : VExpr := .lam prop (disj (eqProp (.bvar 0) marker.lift) p.lift)
/-- Newest-first context containing a proof of `p` and the proposition `p` itself. -/
def context : List VExpr := [.bvar 0, prop]
/-- Extend the assumption context by a proposition at which the predicates are compared. -/
def pointContext : List VExpr := prop :: context
/-- The Diaconescu predicate marked by `True`, in the context of an assumed `p`. -/
def left : VExpr := predicate (.const ``True []) (.bvar 1)
/-- The Diaconescu predicate marked by `False`, in the same context. -/
def right : VExpr := predicate (.const ``False []) (.bvar 1)
/-- The left predicate evaluated at the newest proposition variable. -/
def leftCase : VExpr := disj (eqProp (.bvar 0) (.const ``True [])) (.bvar 2)
/-- The right predicate evaluated at the newest proposition variable. -/
def rightCase : VExpr := disj (eqProp (.bvar 0) (.const ``False [])) (.bvar 2)
/-- Use the assumed proof of `p` to establish either marked disjunction, ignoring the source
disjunct. -/
def implication (marker : VExpr) : VExpr :=
  .app (.app (.app (.const ``Or.inr []) (eqProp (.bvar 1) marker)) (.bvar 3)) (.bvar 2)
/-- Apply propositional extensionality to the two marked disjunctions, using their common true
disjunct `p`. -/
def pointBody : VExpr := .app (.app (.app (.const ``propext []) leftCase) rightCase)
  (.app (.app (.app (.app (.const ``Iff.intro []) leftCase) rightCase)
    (.lam leftCase (implication (.const ``False [])))) (.lam rightCase (implication (.const ``True []))))
/-- Abstract the proposition variable to obtain pointwise equality of the two predicates. -/
def pointProof : VExpr := .lam prop pointBody
/-- Apply function extensionality to the pointwise predicate equality under the assumption `p`. -/
def body : VExpr := .app (.app (.app (.app (.app (.const ``funext [one, one]) prop) family) left) right) pointProof

theorem native_body : declaration.value = .lam prop (.lam (.bvar 0) body) := rfl

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (trueLookup : env.constants ``True = some trueConstant)
    (falseLookup : env.constants ``False = some falseConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (iffIntroLookup : env.constants ``Iff.intro = some iffIntroConstant)
    (propextLookup : env.constants ``propext = some DeclarationPolicy.propExtAxiom.toVConstant)
    (funextLookup : env.constants ``funext = some FunctionExtensionality.declaration.toVConstant)

include eqLookup trueLookup falseLookup orLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup in
theorem point_body : env.HasType 0 pointContext pointBody (eqProp leftCase rightCase) := by beta_type

include eqLookup trueLookup falseLookup orLookup in
theorem point_type : env.IsDefEq 0 pointContext
    (EqualityRules.eqApp one (.app family.lift (.bvar 0))
      (.app left.lift (.bvar 0)) (.app right.lift (.bvar 0)))
    (eqProp leftCase rightCase) prop := by
  have hfamily : env.IsDefEq 0 pointContext (.app family.lift (.bvar 0)) prop (.sort one) :=
    VEnv.IsDefEq.beta (B := .sort one) (by beta_type) (by beta_type)
  have hl : env.IsDefEq 0 pointContext (.app left.lift (.bvar 0)) leftCase prop :=
    VEnv.IsDefEq.beta (B := prop) (by beta_type) (by beta_type)
  have hr : env.IsDefEq 0 pointContext (.app right.lift (.bvar 0)) rightCase prop :=
    VEnv.IsDefEq.beta (B := prop) (by beta_type) (by beta_type)
  have heq : env.HasType 0 pointContext (.const ``Eq [one]) (eqConstant.type.instL [one]) := by beta_type
  exact VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF heq hfamily)
    (convert_eq hl hfamily.symm)) (convert_eq hr hfamily.symm)

include eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup in
theorem point_typed : env.HasType 0 context pointProof
    (FunctionSpace.pointwise one prop family left right) := by
  refine VEnv.HasType.lam (by beta_type) ?_
  exact convert (point_body eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup)
    (point_type eqLookup trueLookup falseLookup orLookup).symm

theorem family_type : env.IsDefEq 0 context familyType predicateType (.sort (.imax one one)) :=
  VEnv.IsDefEq.forallEDF (by beta_type)
    (VEnv.IsDefEq.beta (B := .sort one) (by beta_type) (by beta_type))

include eqLookup trueLookup falseLookup orLookup in
theorem result_type : env.IsDefEq 0 context
    (EqualityRules.eqApp (.imax one one) familyType left right)
    (EqualityRules.eqApp one predicateType left right) prop := by
  have heq : env.IsDefEq 0 context (.const ``Eq [.imax one one]) (.const ``Eq [one])
      (eqConstant.type.instL [.imax one one]) :=
    .constDF eqLookup (by decide) (by decide) rfl (.cons (by beta_universe) .nil)
  exact VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF heq family_type)
    (by beta_type : env.HasType 0 context left familyType)) (by beta_type)

include eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup funextLookup in
theorem body_typed : env.HasType 0 context body (EqualityRules.eqApp one predicateType left right) := by
  have hc : env.HasType 0 context (.const ``funext [one, one])
      (FunctionExtensionality.declaration.type.instL [one, one]) := by beta_type
  have hα := VEnv.HasType.app (a := prop) hc (by beta_type)
  have hβ := VEnv.HasType.app (a := family) hα (by beta_type)
  have hf := VEnv.HasType.app (a := left) hβ (by beta_type)
  have hg := VEnv.HasType.app (a := right) hf (by beta_type)
  have hh := VEnv.HasType.app hg
    (point_typed eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup)
  exact convert hh (result_type eqLookup trueLookup falseLookup orLookup)

include eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup funextLookup in
theorem value_typed : env.HasType declaration.uvars [] declaration.value declaration.type :=
  VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (body_typed eqLookup trueLookup falseLookup orLookup inrLookup iffIntroLookup propextLookup funextLookup))

/-- Extend `DiaconescuPrelude.objects` with the opaque constant `declaration`, without adding a
reduction equation. -/
def objects : List VObject := OpaqueAdmission.output DiaconescuPrelude.objects declaration

theorem step : SafeAdmission.Step (FiniteCertificates.environment DiaconescuPrelude.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl rfl)
    (value_typed rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered DiaconescuPrelude.base_ordered

end VibeMath.Research.DiaconescuPredicates
