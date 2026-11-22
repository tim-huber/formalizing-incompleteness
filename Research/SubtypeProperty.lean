import Research.SubtypeReduction

/-! A body-checked proof of the exact native subtype property proposition. -/

open Lean4Lean

namespace VibeMath.Research.SubtypeProperty

open NativeDeclarationData ClassicalAdmission SubtypeDefinitions BetaTyping

/-- The exact `Subtype.property` header with a primitive-recursive proof body returning the
constructor's predicate evidence. -/
def declaration : VDefVal :=
  { name := ``Subtype.property, uvars := 1, type := (nativeConstant% Subtype.property).type,
    value := vexpr(fun {α : Sort u} {p : α → Prop} (s : Subtype p) =>
      @Subtype.rec.{0, u} α p (fun s => p (@Subtype.val α p s)) (fun _ h => h) s) }

/-- Apply the admitted subtype-value projection to an explicit type, predicate, and subtype value. -/
def projection (α p s : VExpr) : VExpr :=
  .app (.app (.app (.const ``Subtype.val [.param 0]) α) p) s
/-- The dependent proposition that the predicate holds of the subtype value's projection. -/
def motive : VExpr := .lam (subtype (.bvar 2) (.bvar 1))
  (.app (.bvar 2) (projection (.bvar 3) (.bvar 2) (.bvar 0)))
/-- Extend the subtype context by a constructor value and its predicate proof, newest proof first. -/
def branchContext : List VExpr := .app (.bvar 2) (.bvar 0) :: .bvar 2 :: context

/-- Construct the subtype value inside the property recursor's branch context. -/
def constructor : VExpr :=
  .app (.app (.app (.app (.const ``Subtype.mk [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0)
/-- The constructor branch returning its predicate proof. -/
def branch : VExpr := .lam (.bvar 2) (.lam (.app (.bvar 2) (.bvar 0)) (.bvar 0))
/-- Use the proposition-valued subtype recursor to prove the predicate of the projected value. -/
def body : VExpr := .app (.app (.app (.app (.app (.const ``Subtype.rec [.zero, .param 0])
  (.bvar 2)) (.bvar 1)) motive) branch) (.bvar 0)

variable {env : VEnv}
    (subtypeLookup : env.constants ``Subtype = some subtypeConstant)
    (mkLookup : env.constants ``Subtype.mk = some subtypeMkConstant)
    (recLookup : env.constants ``Subtype.rec = some subtypeRecConstant)
    (casesLookup : env.constants ``Subtype.casesOn = some casesOn.toVConstant)
    (valLookup : env.constants ``Subtype.val = some val.toVConstant)

include subtypeLookup valLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include subtypeLookup mkLookup recLookup casesLookup valLookup in
theorem branch_typed (ordered : env.Ordered) (valEquation : env.defeqs val.toDefEq)
    (casesEquation : env.defeqs casesOn.toDefEq) (recEquation : env.defeqs subtypeEquation) :
    env.HasType 1 context branch
      (.forallE (.bvar 2) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (motive.liftN 2) constructor))) := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)
  have hval : env.IsDefEq 1 branchContext
      (projection (.bvar 4) (.bvar 3) constructor) (.bvar 1) (.bvar 4) :=
    (SubtypeReduction.val_reduce subtypeLookup mkLookup recLookup casesLookup
      valEquation casesEquation recEquation).weakN ordered
      (.succ (.succ (.one (A := subtype (.bvar 1) (.bvar 0)))))
  have hp : env.HasType 1 branchContext (.bvar 3) (.forallE (.bvar 4) (.sort .zero)) := by beta_type
  have hβ : env.IsDefEq 1 branchContext (.app (motive.liftN 2) constructor)
      (.app (.bvar 3) (projection (.bvar 4) (.bvar 3) constructor)) (.sort .zero) :=
    VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type)
  exact convert (by beta_type) (hβ.trans (VEnv.IsDefEq.appDF hp hval)).symm

include subtypeLookup mkLookup recLookup casesLookup valLookup in
theorem body_typed (ordered : env.Ordered) (valEquation : env.defeqs val.toDefEq)
    (casesEquation : env.defeqs casesOn.toDefEq) (recEquation : env.defeqs subtypeEquation) :
    env.HasType 1 context body (.app (.bvar 1) (projection (.bvar 2) (.bvar 1) (.bvar 0))) := by
  have hc : env.HasType 1 context (.const ``Subtype.rec [.zero, .param 0])
      (subtypeRecConstant.type.instL [.zero, .param 0]) := by beta_type
  have hα := VEnv.HasType.app (a := .bvar 2) hc (by beta_type)
  have hp := VEnv.HasType.app (a := .bvar 1) hα (by beta_type)
  have hm := VEnv.HasType.app (a := motive) hp (by beta_type)
  have hb := VEnv.HasType.app hm
    (branch_typed subtypeLookup mkLookup recLookup casesLookup valLookup ordered
      valEquation casesEquation recEquation)
  exact convert (VEnv.HasType.app (a := .bvar 0) hb (by beta_type))
    (VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type))

include subtypeLookup mkLookup recLookup casesLookup valLookup in
theorem value_typed (ordered : env.Ordered) (valEquation : env.defeqs val.toDefEq)
    (casesEquation : env.defeqs casesOn.toDefEq) (recEquation : env.defeqs subtypeEquation) :
    env.HasType declaration.uvars [] declaration.value declaration.type :=
  VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type)
      (body_typed subtypeLookup mkLookup recLookup casesLookup valLookup ordered
        valEquation casesEquation recEquation)))

/-- Extend `SubtypeDefinitions.objects` with the opaque constant `declaration`, without adding a
reduction equation. -/
def objects : List VObject := OpaqueAdmission.output SubtypeDefinitions.objects declaration

theorem step : SafeAdmission.Step (FiniteCertificates.environment SubtypeDefinitions.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl)
    (value_typed rfl rfl rfl rfl rfl SubtypeDefinitions.base_ordered (by decide) (by decide) (by decide)) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered SubtypeDefinitions.base_ordered

end VibeMath.Research.SubtypeProperty
