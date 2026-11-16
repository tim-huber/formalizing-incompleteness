import Research.LogicalAdmission
import Research.OpaqueAdmission
import Research.PropositionalRules
import Research.EqualityRules

/-! Admit native equality transport, false elimination, and conjunction
projections, with separately checked core bodies. Theorems remain opaque. -/

open Lean4Lean

namespace VibeMath.Research.LogicalDefinitions

open NativeDeclarationData LogicalAdmission

/-- Core declaration data exported from `Eq.ndrec`. Its header and body require separate admission
proofs. -/
def ndrec : VDefVal := nativeDefinition% Eq.ndrec

theorem ndrec_header {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant) :
    ndrec.toVConstant.WF env := ⟨_, by type_tac⟩

theorem ndrec_body {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (recLookup : env.constants ``Eq.rec = some eqRecConstant) :
    env.HasType ndrec.uvars [] ndrec.value ndrec.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
      (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)))))
  let eq := EqualityRules.eqApp (.param 1)
  let Γ := [eq (.bvar 4) (.bvar 3) (.bvar 0), .bvar 3,
    .app (.bvar 0) (.bvar 1), .forallE (.bvar 1) (.sort (.param 0)),
    .bvar 0, .sort (.param 1)]
  let motive := VExpr.lam (.bvar 5)
    (.lam (eq (.bvar 6) (.bvar 5) (.bvar 0)) (.app (.bvar 5) (.bvar 1)))
  have hc : env.HasType 2 Γ (.const ``Eq.rec [.param 0, .param 1])
      (eqRecConstant.type.instL [.param 0, .param 1]) := by type_tac
  have hα := VEnv.HasType.app (a := .bvar 5) hc (by type_tac)
  have ha := VEnv.HasType.app (a := .bvar 4) hα (by type_tac)
  have hm := VEnv.HasType.app (a := motive) ha (by type_tac)
  have firstRefl : env.IsDefEq 2 Γ (.app motive (.bvar 4))
      (.lam (eq (.bvar 5) (.bvar 4) (.bvar 4)) (.app (.bvar 4) (.bvar 5)))
      (.forallE (eq (.bvar 5) (.bvar 4) (.bvar 4)) (.sort (.param 0))) := by
    refine VEnv.IsDefEq.beta
      (B := .forallE (eq (.bvar 6) (.bvar 5) (.bvar 0)) (.sort (.param 0))) ?_ ?_ <;> type_tac
  have reductionRefl : env.IsDefEq 2 Γ
      (.app (.app motive (.bvar 4)) (.app (.app (.const ``Eq.refl [.param 1]) (.bvar 5)) (.bvar 4)))
      (.app (.bvar 3) (.bvar 4)) (.sort (.param 0)) := by
    refine (VEnv.IsDefEq.appDF firstRefl (by type_tac)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort (.param 0)) ?_ ?_ <;> type_tac
  have firstResult : env.IsDefEq 2 Γ (.app motive (.bvar 1))
      (.lam (eq (.bvar 5) (.bvar 4) (.bvar 1)) (.app (.bvar 4) (.bvar 2)))
      (.forallE (eq (.bvar 5) (.bvar 4) (.bvar 1)) (.sort (.param 0))) := by
    refine VEnv.IsDefEq.beta
      (B := .forallE (eq (.bvar 6) (.bvar 5) (.bvar 0)) (.sort (.param 0))) ?_ ?_ <;> type_tac
  have reductionResult : env.IsDefEq 2 Γ
      (.app (.app motive (.bvar 1)) (.bvar 0))
      (.app (.bvar 3) (.bvar 1)) (.sort (.param 0)) := by
    refine (VEnv.IsDefEq.appDF firstResult (by type_tac)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort (.param 0)) ?_ ?_ <;> type_tac
  have hr := VEnv.HasType.app hm
    (BetaTyping.convert (by type_tac : env.HasType 2 Γ (.bvar 2) (.app (.bvar 3) (.bvar 4)))
      reductionRefl.symm)
  have hb := VEnv.HasType.app (a := .bvar 1) hr (by type_tac)
  have hh := VEnv.HasType.app (a := .bvar 0) hb (by type_tac)
  exact BetaTyping.convert hh reductionResult

/-- Extend `LogicalAdmission.objects` with the constant and defining equation of `ndrec`. -/
def ndrecObjects : List VObject := DefinitionAdmission.output LogicalAdmission.objects ndrec

theorem ndrec_step : SafeAdmission.Step (FiniteCertificates.environment LogicalAdmission.objects)
    (.def ndrec) (FiniteCertificates.environment ndrecObjects) :=
  DefinitionAdmission.step _ _ (ndrec_header rfl) (ndrec_body rfl rfl rfl) rfl

theorem ndrec_ordered : (FiniteCertificates.environment ndrecObjects).Ordered :=
  ndrec_step.ordered LogicalAdmission.base_ordered

/-- Core declaration data exported from `False.elim`. Its header and body require separate admission
proofs. -/
def falseElim : VDefVal := nativeDefinition% False.elim

theorem falseElim_header {env : VEnv}
    (falseLookup : env.constants ``False = some falseConstant) :
    falseElim.toVConstant.WF env := ⟨_, by type_tac⟩

theorem falseElim_body {env : VEnv}
    (falseLookup : env.constants ``False = some falseConstant)
    (falseRecLookup : env.constants ``False.rec = some falseRecConstant) :
    env.HasType falseElim.uvars [] falseElim.value falseElim.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
  have hc : env.HasType 1 [.const ``False [], .sort (.param 0)]
      (.const ``False.rec [.param 0]) (falseRecConstant.type.instL [.param 0]) := by type_tac
  have hm := VEnv.HasType.app (a := .lam (.const ``False []) (.bvar 2)) hc (by type_tac)
  have hh := VEnv.HasType.app (a := .bvar 0) hm (by type_tac)
  exact BetaTyping.convert hh (by
    refine VEnv.IsDefEq.beta (B := .sort (.param 0)) ?_ ?_ <;> type_tac)

/-- Extend `ndrecObjects` with the constant and defining equation of `falseElim`. -/
def falseElimObjects : List VObject := DefinitionAdmission.output ndrecObjects falseElim

theorem falseElim_step : SafeAdmission.Step (FiniteCertificates.environment ndrecObjects)
    (.def falseElim) (FiniteCertificates.environment falseElimObjects) :=
  DefinitionAdmission.step _ _ (falseElim_header rfl) (falseElim_body rfl rfl) rfl

theorem falseElim_ordered : (FiniteCertificates.environment falseElimObjects).Ordered :=
  falseElim_step.ordered ndrec_ordered

/-- Core declaration data exported from `And.left`. Its header and body require separate admission
proofs. -/
def andLeft : VDefVal := nativeTheorem% And.left

theorem andLeft_header {env : VEnv}
    (andLookup : env.constants ``And = some andConstant) :
    andLeft.toVConstant.WF env := ⟨_, by type_tac⟩

theorem andLeft_body {env : VEnv}
    (andLookup : env.constants ``And = some andConstant)
    (introLookup : env.constants ``And.intro = some andIntroConstant)
    (andRecLookup : env.constants ``And.rec = some andRecConstant) :
    env.HasType andLeft.uvars [] andLeft.value andLeft.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) ?_))
  let conjunction := fun a b => LeanSyntax.binary ``And a b
  let Γ := [conjunction (.bvar 1) (.bvar 0), .sort .zero, .sort .zero]
  have hc : env.HasType 0 Γ (.const ``And.rec [.zero])
      (andRecConstant.type.instL [.zero]) := by type_tac
  have ha := VEnv.HasType.app (a := .bvar 2) hc (by type_tac)
  have hb := VEnv.HasType.app (a := .bvar 1) ha (by type_tac)
  have hm := VEnv.HasType.app
    (a := .lam (conjunction (.bvar 2) (.bvar 1)) (.bvar 3)) hb (by type_tac)
  have hbranch : env.HasType 0 Γ (.lam (.bvar 2) (.lam (.bvar 2) (.bvar 1)))
      (.forallE (.bvar 2) (.forallE (.bvar 2)
        (.app (.lam (conjunction (.bvar 4) (.bvar 3)) (.bvar 5))
          (.app (.app (.app (.app (.const ``And.intro [])
            (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact BetaTyping.type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have hr := VEnv.HasType.app hm hbranch
  have hp := VEnv.HasType.app (a := .bvar 0) hr (by type_tac)
  exact BetaTyping.convert hp (by
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> type_tac)

/-- Extend `falseElimObjects` with the opaque constant `andLeft`, without adding a reduction
equation. -/
def andLeftObjects : List VObject := OpaqueAdmission.output falseElimObjects andLeft

theorem andLeft_step : SafeAdmission.Step (FiniteCertificates.environment falseElimObjects)
    (.opaque andLeft) (FiniteCertificates.environment andLeftObjects) :=
  OpaqueAdmission.step _ _ (andLeft_header rfl) (andLeft_body rfl rfl rfl) rfl

theorem andLeft_ordered : (FiniteCertificates.environment andLeftObjects).Ordered :=
  andLeft_step.ordered falseElim_ordered

/-- Core declaration data exported from `And.right`. Its header and body require separate admission
proofs. -/
def andRight : VDefVal := nativeTheorem% And.right

theorem andRight_header {env : VEnv}
    (andLookup : env.constants ``And = some andConstant) :
    andRight.toVConstant.WF env := ⟨_, by type_tac⟩

theorem andRight_body {env : VEnv}
    (andLookup : env.constants ``And = some andConstant)
    (introLookup : env.constants ``And.intro = some andIntroConstant)
    (andRecLookup : env.constants ``And.rec = some andRecConstant) :
    env.HasType andRight.uvars [] andRight.value andRight.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) ?_))
  let conjunction := fun a b => LeanSyntax.binary ``And a b
  let Γ := [conjunction (.bvar 1) (.bvar 0), .sort .zero, .sort .zero]
  have hc : env.HasType 0 Γ (.const ``And.rec [.zero])
      (andRecConstant.type.instL [.zero]) := by type_tac
  have ha := VEnv.HasType.app (a := .bvar 2) hc (by type_tac)
  have hb := VEnv.HasType.app (a := .bvar 1) ha (by type_tac)
  have hm := VEnv.HasType.app
    (a := .lam (conjunction (.bvar 2) (.bvar 1)) (.bvar 2)) hb (by type_tac)
  have hbranch : env.HasType 0 Γ (.lam (.bvar 2) (.lam (.bvar 2) (.bvar 0)))
      (.forallE (.bvar 2) (.forallE (.bvar 2)
        (.app (.lam (conjunction (.bvar 4) (.bvar 3)) (.bvar 4))
          (.app (.app (.app (.app (.const ``And.intro [])
            (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact BetaTyping.type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have hr := VEnv.HasType.app hm hbranch
  have hp := VEnv.HasType.app (a := .bvar 0) hr (by type_tac)
  exact BetaTyping.convert hp (by
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> type_tac)

/-- Extend `andLeftObjects` with the opaque constant `andRight`, without adding a reduction
equation. -/
def andRightObjects : List VObject := OpaqueAdmission.output andLeftObjects andRight

theorem andRight_step : SafeAdmission.Step (FiniteCertificates.environment andLeftObjects)
    (.opaque andRight) (FiniteCertificates.environment andRightObjects) :=
  OpaqueAdmission.step _ _ (andRight_header rfl) (andRight_body rfl rfl rfl) rfl

theorem andRight_ordered : (FiniteCertificates.environment andRightObjects).Ordered :=
  andRight_step.ordered andLeft_ordered

/-- The logical environment after admitting the derived equality and conjunction operations, through
the right conjunction projection. -/
def objects : List VObject := andRightObjects

theorem history : SafeAdmission.History (FiniteCertificates.environment LogicalAdmission.objects)
    [.def ndrec, .def falseElim, .opaque andLeft, .opaque andRight]
    (FiniteCertificates.environment objects) :=
  .cons ndrec_step (.cons falseElim_step (.cons andLeft_step (.cons andRight_step .nil)))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered := andRight_ordered

theorem arithmetic_signature : LeanTyping.Signature (FiniteCertificates.environment objects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ndrec_lookup : (FiniteCertificates.environment objects).constants ``Eq.ndrec =
    some ⟨2, EqualityRules.eqNdrecType⟩ := rfl

theorem andLeft_lookup : (FiniteCertificates.environment objects).constants ``And.left =
    some ⟨0, PropositionalRules.andLeftType⟩ := rfl

theorem andRight_lookup : (FiniteCertificates.environment objects).constants ``And.right =
    some ⟨0, PropositionalRules.andRightType⟩ := rfl

theorem falseElim_lookup : (FiniteCertificates.environment objects).constants ``False.elim =
    some ⟨1, PropositionalRules.falseElimType⟩ := rfl

end VibeMath.Research.LogicalDefinitions
