import Research.ClassicalAxioms

/-! Native equality congruence and quotient lifting helpers used by funext. -/

open Lean4Lean

namespace VibeMath.Research.ExtensionalityPrelude

open NativeDeclarationData LogicalAdmission BetaTyping

/-- The native `rfl` definition exported as core declaration data for later admission. -/
def reflexivity : VDefVal := nativeDefinition% «rfl»

theorem reflexivity_header {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant) :
    reflexivity.toVConstant.WF env := ⟨_, by type_tac⟩

theorem reflexivity_body {env : VEnv}
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant) :
    env.HasType reflexivity.uvars [] reflexivity.value reflexivity.type := by type_tac

/-- Extend `ClassicalAxioms.objects` with the constant and defining equation of `reflexivity`. -/
def reflexivityObjects : List VObject := DefinitionAdmission.output ClassicalAxioms.objects reflexivity

theorem reflexivity_step : SafeAdmission.Step (FiniteCertificates.environment ClassicalAxioms.objects)
    (.def reflexivity) (FiniteCertificates.environment reflexivityObjects) :=
  DefinitionAdmission.step _ _ (reflexivity_header rfl) (reflexivity_body rfl) rfl

/-- Core declaration data exported from `congrArg`. Its header and body require separate admission
proofs. -/
def congruence : VDefVal := nativeTheorem% congrArg

theorem congruence_header {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant) :
    congruence.toVConstant.WF env := ⟨_, by type_tac⟩

theorem congruence_body {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (rflLookup : env.constants ``«rfl» = some reflexivity.toVConstant)
    (recLookup : env.constants ``Eq.rec = some eqRecConstant) :
    env.HasType congruence.uvars [] congruence.value congruence.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
      (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)))))
  let eq := EqualityRules.eqApp
  let Γ := [eq (.param 0) (.bvar 4) (.bvar 2) (.bvar 1),
    .forallE (.bvar 3) (.bvar 3), .bvar 2, .bvar 1, .sort (.param 1), .sort (.param 0)]
  let motive := VExpr.lam (.bvar 5)
    (.lam (eq (.param 0) (.bvar 6) (.bvar 4) (.bvar 0))
      (eq (.param 1) (.bvar 6) (.app (.bvar 3) (.bvar 5)) (.app (.bvar 3) (.bvar 1))))
  have hc : env.HasType 2 Γ (.const ``Eq.rec [.zero, .param 0])
      (eqRecConstant.type.instL [.zero, .param 0]) := by type_tac
  have hα := VEnv.HasType.app (a := .bvar 5) hc (by type_tac)
  have ha := VEnv.HasType.app (a := .bvar 3) hα (by type_tac)
  have hm := VEnv.HasType.app (a := motive) ha (by type_tac)
  have firstRefl : env.IsDefEq 2 Γ (.app motive (.bvar 3))
      (.lam (eq (.param 0) (.bvar 5) (.bvar 3) (.bvar 3))
        (eq (.param 1) (.bvar 5) (.app (.bvar 2) (.bvar 4)) (.app (.bvar 2) (.bvar 4))))
      (.forallE (eq (.param 0) (.bvar 5) (.bvar 3) (.bvar 3)) (.sort .zero)) := by
    refine VEnv.IsDefEq.beta
      (B := .forallE (eq (.param 0) (.bvar 6) (.bvar 4) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> type_tac
  have reductionRefl : env.IsDefEq 2 Γ
      (.app (.app motive (.bvar 3)) (.app (.app (.const ``Eq.refl [.param 0]) (.bvar 5)) (.bvar 3)))
      (eq (.param 1) (.bvar 4) (.app (.bvar 1) (.bvar 3)) (.app (.bvar 1) (.bvar 3))) (.sort .zero) := by
    refine (VEnv.IsDefEq.appDF firstRefl (by type_tac)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> type_tac
  have firstResult : env.IsDefEq 2 Γ (.app motive (.bvar 2))
      (.lam (eq (.param 0) (.bvar 5) (.bvar 3) (.bvar 2))
        (eq (.param 1) (.bvar 5) (.app (.bvar 2) (.bvar 4)) (.app (.bvar 2) (.bvar 3))))
      (.forallE (eq (.param 0) (.bvar 5) (.bvar 3) (.bvar 2)) (.sort .zero)) := by
    refine VEnv.IsDefEq.beta
      (B := .forallE (eq (.param 0) (.bvar 6) (.bvar 4) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> type_tac
  have reductionResult : env.IsDefEq 2 Γ (.app (.app motive (.bvar 2)) (.bvar 0))
      (eq (.param 1) (.bvar 4) (.app (.bvar 1) (.bvar 3)) (.app (.bvar 1) (.bvar 2))) (.sort .zero) := by
    refine (VEnv.IsDefEq.appDF firstResult (by type_tac)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> type_tac
  have hr := VEnv.HasType.app hm (convert
    (by type_tac : env.HasType 2 Γ
      (.app (.app (.const ``«rfl» [.param 1]) (.bvar 4)) (.app (.bvar 1) (.bvar 3)))
      (eq (.param 1) (.bvar 4) (.app (.bvar 1) (.bvar 3)) (.app (.bvar 1) (.bvar 3))))
    reductionRefl.symm)
  have hb := VEnv.HasType.app (a := .bvar 2) hr (by type_tac)
  have hh := VEnv.HasType.app (a := .bvar 0) hb (by type_tac)
  exact convert hh reductionResult

/-- Extend `reflexivityObjects` with the opaque constant `congruence`, without adding a reduction
equation. -/
def congruenceObjects : List VObject := OpaqueAdmission.output reflexivityObjects congruence

theorem congruence_step : SafeAdmission.Step (FiniteCertificates.environment reflexivityObjects)
    (.opaque congruence) (FiniteCertificates.environment congruenceObjects) :=
  OpaqueAdmission.step _ _ (congruence_header rfl) (congruence_body rfl rfl rfl rfl) rfl

/-- Core declaration data exported from `Quot.liftOn`. Its header and body require separate
admission proofs. -/
def liftOn : VDefVal := nativeDefinition% Quot.liftOn

theorem liftOn_header {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst) :
    liftOn.toVConstant.WF env := ⟨_, by type_tac⟩

theorem liftOn_body {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst)
    (liftLookup : env.constants ``Quot.lift = some quotLiftConst) :
    env.HasType liftOn.uvars [] liftOn.value liftOn.type := by type_tac

/-- Extend `congruenceObjects` with the constant and defining equation of `liftOn`. -/
def objects : List VObject := DefinitionAdmission.output congruenceObjects liftOn

theorem liftOn_step : SafeAdmission.Step (FiniteCertificates.environment congruenceObjects)
    (.def liftOn) (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (liftOn_header rfl rfl) (liftOn_body rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ClassicalAxioms.objects)
    [.def reflexivity, .opaque congruence, .def liftOn] (FiniteCertificates.environment objects) :=
  .cons reflexivity_step (.cons congruence_step (.cons liftOn_step .nil))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ClassicalAxioms.base_ordered

end VibeMath.Research.ExtensionalityPrelude
