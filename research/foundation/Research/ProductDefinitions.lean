import Research.NatBelowDefinition

/-!
Check native product elimination and projection definitions against the formal
core package before admitting their defining equations.
-/

open Lean4Lean

namespace VibeMath.Research.ProductDefinitions

open NativeDeclarationData ProductAdmission FiniteCertificates

/-- Core declaration data exported from `PProd.casesOn`. Its header and body require separate
admission proofs. -/
def casesOn : VDefVal := nativeDefinition% PProd.casesOn
/-- Core declaration data exported from `PProd.fst`. Its header and body require separate admission
proofs. -/
def fst : VDefVal := nativeDefinition% PProd.fst
/-- Core declaration data exported from `PProd.snd`. Its header and body require separate admission
proofs. -/
def snd : VDefVal := nativeDefinition% PProd.snd

variable {env : VEnv}
    (pprod : env.constants ``PProd = some pprodConstant)
    (constructorType : env.constants ``PProd.mk = some mkConstant)
    (recursor : env.constants ``PProd.rec = some prodRecConstant)
    (cases : env.constants ``PProd.casesOn = some casesOn.toVConstant)

include pprod constructorType in
theorem casesOn_header : casesOn.toVConstant.WF env := ⟨_, by type_tac⟩

include pprod constructorType recursor in
theorem casesOn_body : env.HasType casesOn.uvars [] casesOn.value casesOn.type := by type_tac

include pprod in
theorem fst_header : fst.toVConstant.WF env := ⟨_, by type_tac⟩

include pprod in
theorem snd_header : snd.toVConstant.WF env := ⟨_, by type_tac⟩

/-- The universe-polymorphic core product type at the two ambient universe parameters. -/
def product (a b : VExpr) : VExpr :=
  .app (.app (.const ``PProd [.param 0, .param 1]) a) b

/-- Newest-first context containing a product value, its second component type, and its first
component type. -/
def context : List VExpr := [product (.bvar 1) (.bvar 0), .sort (.param 1), .sort (.param 0)]

/-- Implement the first projection by `PProd.casesOn` with the first component type as constant
motive. -/
def fstInner : VExpr :=
  .app (.app (.app (.app (.app (.const ``PProd.casesOn [.param 0, .param 0, .param 1])
    (.bvar 2)) (.bvar 1)) (.lam (product (.bvar 2) (.bvar 1)) (.bvar 3))) (.bvar 0))
    (.lam (.bvar 2) (.lam (.bvar 2) (.bvar 1)))

/-- Implement the second projection by `PProd.casesOn` with the second component type as constant
motive. -/
def sndInner : VExpr :=
  .app (.app (.app (.app (.app (.const ``PProd.casesOn [.param 1, .param 0, .param 1])
    (.bvar 2)) (.bvar 1)) (.lam (product (.bvar 2) (.bvar 1)) (.bvar 2))) (.bvar 0))
    (.lam (.bvar 2) (.lam (.bvar 2) (.bvar 0)))

include pprod constructorType cases in
theorem fst_inner : env.HasType 2 context fstInner (.bvar 2) := by
  have hc : env.HasType 2 context (.const ``PProd.casesOn [.param 0, .param 0, .param 1])
      (casesOn.type.instL [.param 0, .param 0, .param 1]) :=
    VEnv.HasType.const cases (by decide) rfl
  have ha := VEnv.HasType.app (a := .bvar 2) hc (by type_tac)
  have hb := VEnv.HasType.app (a := .bvar 1) ha (by type_tac)
  have hm := VEnv.HasType.app
    (a := .lam (product (.bvar 2) (.bvar 1)) (.bvar 3)) hb (by type_tac)
  have hp := VEnv.HasType.app (a := .bvar 0) hm (by type_tac)
  have hbranch : env.HasType 2 context (.lam (.bvar 2) (.lam (.bvar 2) (.bvar 1)))
      (.forallE (.bvar 2) (.forallE (.bvar 2)
        (.app (.lam (product (.bvar 4) (.bvar 3)) (.bvar 5))
          (.app (.app (.app (.app (.const ``PProd.mk [.param 0, .param 1])
            (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact BetaTyping.type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have happ := VEnv.HasType.app hp hbranch
  have hresult : env.IsDefEq 2 context
      (.app (.lam (product (.bvar 2) (.bvar 1)) (.bvar 3)) (.bvar 0))
      (.bvar 2) (.sort (.param 0)) := by
    refine VEnv.IsDefEq.beta (B := .sort (.param 0)) ?_ ?_ <;> type_tac
  exact BetaTyping.convert happ hresult

include pprod constructorType cases in
theorem snd_inner : env.HasType 2 context sndInner (.bvar 1) := by
  have hc : env.HasType 2 context (.const ``PProd.casesOn [.param 1, .param 0, .param 1])
      (casesOn.type.instL [.param 1, .param 0, .param 1]) :=
    VEnv.HasType.const cases (by decide) rfl
  have ha := VEnv.HasType.app (a := .bvar 2) hc (by type_tac)
  have hb := VEnv.HasType.app (a := .bvar 1) ha (by type_tac)
  have hm := VEnv.HasType.app
    (a := .lam (product (.bvar 2) (.bvar 1)) (.bvar 2)) hb (by type_tac)
  have hp := VEnv.HasType.app (a := .bvar 0) hm (by type_tac)
  have hbranch : env.HasType 2 context (.lam (.bvar 2) (.lam (.bvar 2) (.bvar 0)))
      (.forallE (.bvar 2) (.forallE (.bvar 2)
        (.app (.lam (product (.bvar 4) (.bvar 3)) (.bvar 4))
          (.app (.app (.app (.app (.const ``PProd.mk [.param 0, .param 1])
            (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact BetaTyping.type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have happ := VEnv.HasType.app hp hbranch
  have hresult : env.IsDefEq 2 context
      (.app (.lam (product (.bvar 2) (.bvar 1)) (.bvar 2)) (.bvar 0))
      (.bvar 1) (.sort (.param 1)) := by
    refine VEnv.IsDefEq.beta (B := .sort (.param 1)) ?_ ?_ <;> type_tac
  exact BetaTyping.convert happ hresult

include pprod constructorType cases in
theorem fst_body : env.HasType fst.uvars [] fst.value fst.type :=
  VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) (fst_inner pprod constructorType cases)))

include pprod constructorType cases in
theorem snd_body : env.HasType snd.uvars [] snd.value snd.type :=
  VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) (snd_inner pprod constructorType cases)))

/-- Extend `NatBelowDefinition.objects` with the constant and defining equation of `casesOn`. -/
def casesObjects := DefinitionAdmission.output NatBelowDefinition.objects casesOn
/-- Extend `casesObjects` with the constant and defining equation of `fst`. -/
def fstObjects := DefinitionAdmission.output casesObjects fst
/-- Extend `fstObjects` with the constant and defining equation of `snd`. -/
def objects := DefinitionAdmission.output fstObjects snd

theorem casesOn_step : SafeAdmission.Step (environment NatBelowDefinition.objects) (.def casesOn)
    (environment casesObjects) :=
  DefinitionAdmission.step _ _ (casesOn_header rfl rfl) (casesOn_body rfl rfl rfl) rfl

theorem fst_step : SafeAdmission.Step (environment casesObjects) (.def fst)
    (environment fstObjects) :=
  DefinitionAdmission.step _ _ (fst_header rfl) (fst_body rfl rfl rfl) rfl

theorem snd_step : SafeAdmission.Step (environment fstObjects) (.def snd)
    (environment objects) :=
  DefinitionAdmission.step _ _ (snd_header rfl) (snd_body rfl rfl rfl) rfl

theorem history : SafeAdmission.History (environment NatBelowDefinition.objects)
    [.def casesOn, .def fst, .def snd] (environment objects) :=
  .cons casesOn_step (.cons fst_step (.cons snd_step .nil))

theorem base_ordered : (environment objects).Ordered := history.ordered NatBelowDefinition.base_ordered

end VibeMath.Research.ProductDefinitions
