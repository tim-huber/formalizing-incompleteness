import Research.SubtypeProperty

/-! Native Classical.choose and its proof that the chosen value satisfies
its predicate, checked using the subtype witness package. -/

open Lean4Lean

namespace VibeMath.Research.ChoiceDefinitions

open NativeDeclarationData ClassicalAdmission LogicalAdmission BetaTyping

/-- Core declaration data exported from `Classical.choose`. Its header and body require separate
admission proofs. -/
def choose : VDefVal := nativeDefinition% Classical.choose
/-- Core declaration data exported from `Classical.choose_spec`. Its header and body require
separate admission proofs. -/
def specification : VDefVal := nativeTheorem% Classical.choose_spec

/-- Apply indefinite description to the domain, predicate, and existential evidence in the
three-variable choice context. -/
def descriptionCall : VExpr := .app (.app (.app (.const ``Classical.indefiniteDescription [.param 0])
  (.bvar 2)) (.bvar 1)) (.bvar 0)
/-- Project the value from the subtype returned by indefinite description. -/
def selected : VExpr := .app (.app (.app (.const ``Subtype.val [.param 0]) (.bvar 2))
  (ChoiceWitness.predicate (.bvar 2) (.bvar 1))) descriptionCall
/-- The corresponding `Classical.choose` call in the same three-variable context. -/
def chooseCall : VExpr := .app (.app (.app (.const ``Classical.choose [.param 0])
  (.bvar 2)) (.bvar 1)) (.bvar 0)
/-- Project the predicate proof from the subtype returned by indefinite description. -/
def proofBody : VExpr := .app (.app (.app (.const ``Subtype.property [.param 0]) (.bvar 2))
  (ChoiceWitness.predicate (.bvar 2) (.bvar 1))) descriptionCall

variable {env : VEnv}
    (existsLookup : env.constants ``Exists = some existsConstant)
    (valLookup : env.constants ``Subtype.val = some SubtypeDefinitions.val.toVConstant)
    (propertyLookup : env.constants ``Subtype.property = some SubtypeProperty.declaration.toVConstant)
    (descriptionLookup : env.constants ``Classical.indefiniteDescription = some ChoiceWitness.description.toVConstant)
    (chooseLookup : env.constants ``Classical.choose = some choose.toVConstant)

include existsLookup in
theorem choose_header : choose.toVConstant.WF env := ⟨_, by beta_type⟩

include existsLookup valLookup descriptionLookup in
theorem choose_body : env.HasType choose.uvars [] choose.value choose.type := by beta_type

include existsLookup valLookup descriptionLookup in
theorem choose_unfold (equation : env.defeqs choose.toDefEq) :
    env.IsDefEq 1 ChoiceWitness.context chooseCall selected (.bvar 2) := by
  have h : env.IsDefEq 1 ChoiceWitness.context (.const ``Classical.choose [.param 0])
      choose.value choose.type := .extra equation (ls := [.param 0]) (by decide) rfl
  have hα := apply_lambda_right (a := .bvar 2) h (by beta_type) (by beta_type)
  have hp := apply_lambda_right (a := .bvar 1) hα (by beta_type) (by beta_type)
  exact apply_lambda_right (a := .bvar 0) hp (by beta_type) (by beta_type)

include existsLookup chooseLookup in
theorem specification_header : specification.toVConstant.WF env := ⟨_, by beta_type⟩

include existsLookup valLookup propertyLookup descriptionLookup in
theorem specification_body (equation : env.defeqs choose.toDefEq) :
    env.HasType specification.uvars [] specification.value specification.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  have hp : env.HasType 1 ChoiceWitness.context (.bvar 1) (.forallE (.bvar 2) (.sort .zero)) := by beta_type
  have hv : env.HasType 1 ChoiceWitness.context proofBody (.app (.bvar 1) selected) := by beta_type
  exact convert hv (VEnv.IsDefEq.appDF hp
    (choose_unfold existsLookup valLookup descriptionLookup equation).symm)

/-- Extend `SubtypeProperty.objects` with the constant and defining equation of `choose`. -/
def chooseObjects : List VObject := DefinitionAdmission.output SubtypeProperty.objects choose
/-- Extend `chooseObjects` with the opaque constant `specification`, without adding a reduction
equation. -/
def objects : List VObject := OpaqueAdmission.output chooseObjects specification

theorem choose_step : SafeAdmission.Step (FiniteCertificates.environment SubtypeProperty.objects)
    (.def choose) (FiniteCertificates.environment chooseObjects) :=
  DefinitionAdmission.step _ _ (choose_header rfl) (choose_body rfl rfl rfl) rfl

theorem specification_step : SafeAdmission.Step (FiniteCertificates.environment chooseObjects)
    (.opaque specification) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (specification_header rfl rfl)
    (specification_body rfl rfl rfl rfl (by decide)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment SubtypeProperty.objects)
    [.def choose, .opaque specification] (FiniteCertificates.environment objects) :=
  .cons choose_step (.cons specification_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered SubtypeProperty.base_ordered

end VibeMath.Research.ChoiceDefinitions
