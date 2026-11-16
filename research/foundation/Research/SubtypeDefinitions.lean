import Research.ChoiceWitness

/-! Check the native subtype eliminator and value projection. -/

open Lean4Lean

namespace VibeMath.Research.SubtypeDefinitions

open NativeDeclarationData ClassicalAdmission BetaTyping

/-- Core declaration data exported from `Subtype.casesOn`. Its header and body require separate
admission proofs. -/
def casesOn : VDefVal := nativeDefinition% Subtype.casesOn
/-- Core declaration data exported from `Subtype.val`. Its header and body require separate
admission proofs. -/
def val : VDefVal := nativeDefinition% Subtype.val

/-- Apply the universe-polymorphic subtype former to a type and predicate. -/
def subtype (α p : VExpr) : VExpr := .app (.app (.const ``Subtype [.param 0]) α) p
/-- Newest-first context containing a subtype value, its predicate, and the underlying type. -/
def context : List VExpr := [subtype (.bvar 1) (.bvar 0),
  .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
/-- The constant underlying-type motive for extracting a subtype's value. -/
def motive : VExpr := .lam (subtype (.bvar 2) (.bvar 1)) (.bvar 3)
/-- The subtype-constructor branch returning its value and ignoring the predicate proof. -/
def branch : VExpr := .lam (.bvar 2) (.lam (.app (.bvar 2) (.bvar 0)) (.bvar 1))
/-- Implement `Subtype.val` via `Subtype.casesOn` with the value-extraction branch. -/
def body : VExpr := .app (.app (.app (.app (.app (.const ``Subtype.casesOn [.param 0, .param 0])
  (.bvar 2)) (.bvar 1)) motive) (.bvar 0)) branch

variable {env : VEnv}
    (subtypeLookup : env.constants ``Subtype = some subtypeConstant)
    (mkLookup : env.constants ``Subtype.mk = some subtypeMkConstant)
    (recLookup : env.constants ``Subtype.rec = some subtypeRecConstant)
    (casesLookup : env.constants ``Subtype.casesOn = some casesOn.toVConstant)

include subtypeLookup mkLookup in
theorem casesOn_header : casesOn.toVConstant.WF env := ⟨_, by type_tac⟩

include subtypeLookup mkLookup recLookup in
theorem casesOn_body : env.HasType casesOn.uvars [] casesOn.value casesOn.type := by type_tac

include subtypeLookup in
theorem val_header : val.toVConstant.WF env := ⟨_, by type_tac⟩

include subtypeLookup mkLookup casesLookup in
theorem val_inner : env.HasType 1 context body (.bvar 2) := by
  have hc : env.HasType 1 context (.const ``Subtype.casesOn [.param 0, .param 0])
      (casesOn.type.instL [.param 0, .param 0]) := by type_tac
  have hα := VEnv.HasType.app (a := .bvar 2) hc (by type_tac)
  have hp := VEnv.HasType.app (a := .bvar 1) hα (by type_tac)
  have hm := VEnv.HasType.app (a := motive) hp (by type_tac)
  have hs := VEnv.HasType.app (a := .bvar 0) hm (by type_tac)
  have hb : env.HasType 1 context branch
      (.forallE (.bvar 2) (.forallE (.app (.bvar 2) (.bvar 0))
        (.app (.lam (subtype (.bvar 4) (.bvar 3)) (.bvar 5))
          (.app (.app (.app (.app (.const ``Subtype.mk [.param 0]) (.bvar 4))
            (.bvar 3)) (.bvar 1)) (.bvar 0))))) := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact type_at_beta (by type_tac) (by type_tac) (by type_tac)
  exact convert (VEnv.HasType.app hs hb)
    (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by type_tac) (by type_tac))

include subtypeLookup mkLookup casesLookup in
theorem val_body : env.HasType val.uvars [] val.value val.type :=
  VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (val_inner subtypeLookup mkLookup casesLookup)))

/-- Extend `ChoiceWitness.objects` with the constant and defining equation of `casesOn`. -/
def casesObjects : List VObject := DefinitionAdmission.output ChoiceWitness.objects casesOn
/-- Extend `casesObjects` with the constant and defining equation of `val`. -/
def objects : List VObject := DefinitionAdmission.output casesObjects val

theorem casesOn_step : SafeAdmission.Step (FiniteCertificates.environment ChoiceWitness.objects)
    (.def casesOn) (FiniteCertificates.environment casesObjects) :=
  DefinitionAdmission.step _ _ (casesOn_header rfl rfl) (casesOn_body rfl rfl rfl) rfl

theorem val_step : SafeAdmission.Step (FiniteCertificates.environment casesObjects)
    (.def val) (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (val_header rfl) (val_body rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ChoiceWitness.objects)
    [.def casesOn, .def val] (FiniteCertificates.environment objects) :=
  .cons casesOn_step (.cons val_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ChoiceWitness.base_ordered

end VibeMath.Research.SubtypeDefinitions
