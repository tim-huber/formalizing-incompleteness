import Research.ArithmeticOrderSplit

/-! A fourth arithmetic base witness without added object-arithmetic axioms:
every positive natural number is at least one, in Foundation's exact normal form. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticPositiveOne

open NativeDeclarationData NatOrderProofs LogicalAdmission BetaTyping

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Convert positive order evidence into normalized order above one. -/
theorem positive_one (x : Nat) (h : Nat.lt Nat.zero x) :
    Eq (Nat.succ Nat.zero) x ∨ Nat.lt (Nat.succ Nat.zero) x :=
  ArithmeticOrderSplit.le_split (Nat.succ Nat.zero) x h

/-- Normalize a single implication using an explicit excluded-middle witness. -/
theorem implication_nnf (p q : Prop) (f : p → q) (em : p ∨ (p → False)) :
    (p → False) ∨ q :=
  @Or.elim p (p → False) ((p → False) ∨ q) em
    (fun h => Or.inr (f h)) (fun hn => Or.inl hn)

/-- The exact translated positive-one axiom, with successor notation made explicit. -/
theorem positive_one_nnf (x : Nat) :
    (Nat.lt Nat.zero x → False) ∨
      (Eq (Nat.succ Nat.zero) x ∨ Nat.lt (Nat.succ Nat.zero) x) :=
  implication_nnf (Nat.lt Nat.zero x)
    (Eq (Nat.succ Nat.zero) x ∨ Nat.lt (Nat.succ Nat.zero) x)
    (positive_one x) (Classical.em (Nat.lt Nat.zero x))

/-- Native proof syntax for the implication before normal-form conversion. -/
def positive : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticPositiveOne.positive_one
/-- Native proof syntax for the reusable implication conversion. -/
def implication : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticPositiveOne.implication_nnf
/-- Native proof syntax for the exact arithmetic axiom. -/
def normalized : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticPositiveOne.positive_one_nnf

/-- The object-language zero. -/
def zero : VExpr := .const ``Nat.zero []
/-- The object-language one. -/
def one : VExpr := successor zero
/-- Arithmetic's normalized non-strict order above one. -/
def condition (x : VExpr) : VExpr := LeanSyntax.binary ``Or
  (EqualityRules.eqApp (.succ .zero) number one x) (lt one x)

theorem normalized_type : normalized.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.oneLeOfZeroLt := rfl

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (eqLookup : env.constants ``Eq = some eqConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (splitLookup : env.constants ArithmeticOrderSplit.declaration.name =
      some ArithmeticOrderSplit.declaration.toVConstant)

include nat zeroLookup succ ltLookup eqLookup orLookup in
theorem positive_header : positive.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ leLookup ltLookup eqLookup orLookup splitLookup in
theorem positive_body (ordered : env.Ordered)
    (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType positive.uvars [] positive.value positive.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  let Γ := [lt zero (.bvar 0), number]
  have hh : env.HasType 0 Γ (.bvar 0) (le one (.bvar 1)) :=
    convert (by beta_type)
      (unfold_lt nat succ leLookup ordered equation (by beta_type) (by beta_type))
  have hf : env.HasType 0 Γ
      (.app (.app (.const ArithmeticOrderSplit.declaration.name []) one) (.bvar 1))
      (.forallE (le one (.bvar 1)) (ArithmeticOrderSplit.condition one (.bvar 2))) := by beta_type
  have raw := VEnv.HasType.app hf hh
  refine convert (u := .zero) raw ?_
  have ho : env.HasType 0 Γ
      (.app (.const ``Or []) (EqualityRules.eqApp (.succ .zero) number one (.bvar 1)))
      (.forallE (.sort .zero) (.sort .zero)) := by beta_type
  exact VEnv.IsDefEq.appDF ho
    (unfold_lt nat succ leLookup ordered equation (by beta_type) (by beta_type)).symm

variable (falseLookup : env.constants ``False = some falseConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (elimLookup : env.constants ``Or.elim = some ⟨0, PropositionalRules.orElimType⟩)
    (positiveLookup : env.constants positive.name = some positive.toVConstant)
    (implicationLookup : env.constants implication.name = some implication.toVConstant)

include falseLookup orLookup in
theorem implication_header : implication.toVConstant.WF env := ⟨_, by beta_type⟩

include falseLookup orLookup inlLookup inrLookup elimLookup in
theorem implication_body : env.HasType implication.uvars [] implication.value implication.type := by
  beta_type

include nat zeroLookup succ ltLookup eqLookup orLookup falseLookup in
theorem normalized_header : normalized.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ ltLookup eqLookup orLookup positiveLookup implicationLookup in
theorem normalized_body (S : PropositionalRules.Signature env) :
    env.HasType normalized.uvars [] normalized.value normalized.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 [number] (.const implication.name [])
      (implication.type.instL []) := by beta_type
  have hp := VEnv.HasType.app (a := lt zero (.bvar 0)) hc (by beta_type)
  have hq := VEnv.HasType.app (a := condition (.bvar 0)) hp (by beta_type)
  have hf := VEnv.HasType.app (a := .app (.const positive.name []) (.bvar 0)) hq (by beta_type)
  exact VEnv.HasType.app hf (S.excluded_middle (p := lt zero (.bvar 0)) (by beta_type))

/-- Admit the positive-one implication over the checked order environment. -/
def positiveObjects : List VObject := OpaqueAdmission.output ArithmeticOrderSplit.objects positive
/-- Admit the propositional normal-form helper. -/
def implicationObjects : List VObject := OpaqueAdmission.output positiveObjects implication
/-- Admit the arithmetic witness after checking its full proof. -/
def objects : List VObject := OpaqueAdmission.output implicationObjects normalized

theorem positive_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticOrderSplit.objects)
    (.opaque positive) (FiniteCertificates.environment positiveObjects) :=
  OpaqueAdmission.step _ _ (positive_header rfl rfl rfl rfl rfl rfl)
    (positive_body rfl rfl rfl rfl rfl rfl rfl rfl ArithmeticOrderSplit.base_ordered (by decide)) rfl

theorem implication_step : SafeAdmission.Step (FiniteCertificates.environment positiveObjects)
    (.opaque implication) (FiniteCertificates.environment implicationObjects) :=
  OpaqueAdmission.step _ _ (implication_header rfl rfl)
    (implication_body rfl rfl rfl rfl rfl) rfl

/-- The earlier classical interface remains available after every body-checked extension. -/
theorem extends_classical : FiniteCertificates.environment ClassicalBase.objects ≤
    FiniteCertificates.environment implicationObjects :=
  VEnv.LE.trans ArithmeticOrderBase.history.monotone
    (VEnv.LE.trans ArithmeticTransitivity.history.monotone
      (VEnv.LE.trans ArithmeticSuccessorOrder.history.monotone
        (VEnv.LE.trans ArithmeticOrderSplit.step.monotone
          (VEnv.LE.trans positive_step.monotone implication_step.monotone))))

theorem normalized_step : SafeAdmission.Step (FiniteCertificates.environment implicationObjects)
    (.opaque normalized) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (normalized_header rfl rfl rfl rfl rfl rfl rfl)
    (normalized_body rfl rfl rfl rfl rfl rfl rfl rfl
      (ClassicalBase.logic.mono extends_classical)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticOrderSplit.objects)
    [.opaque positive, .opaque implication, .opaque normalized] (FiniteCertificates.environment objects) :=
  .cons positive_step (.cons implication_step (.cons normalized_step .nil))

/-- All six new proof declarations form one chronological, body-checked history. -/
theorem full_history : SafeAdmission.History
    (FiniteCertificates.environment ArithmeticTransitivity.objects)
    [.opaque NatLeInduction.declaration, .opaque ArithmeticSuccessorOrder.declaration,
      .opaque ArithmeticOrderSplit.declaration, .opaque positive, .opaque implication,
      .opaque normalized] (FiniteCertificates.environment objects) :=
  .cons ArithmeticSuccessorOrder.induction_step
    (.cons ArithmeticSuccessorOrder.successor_step (.cons ArithmeticOrderSplit.step history))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticOrderSplit.base_ordered

/-- A genuine object proof of Foundation's fourth required arithmetic base sentence. -/
theorem oneLeOfZeroLt : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.oneLeOfZeroLt) := by
  refine ⟨.const normalized.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const normalized.name [])
      (normalized.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← normalized_type]
  simpa [normalized, VExpr.instL, VLevel.inst] using hc

/-- Preserve the previously established zero-order witness in the enlarged environment. -/
theorem zeroLe : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) := by
  obtain ⟨proof, checked⟩ := ArithmeticTransitivity.zeroLe
  exact ⟨proof, checked.mono full_history.monotone⟩

/-- Preserve positivity of one alongside the new arithmetic witness. -/
theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) := by
  obtain ⟨proof, checked⟩ := ArithmeticTransitivity.zeroLtOne
  exact ⟨proof, checked.mono full_history.monotone⟩

/-- Preserve strict transitivity alongside the new arithmetic witness. -/
theorem ltTrans : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTrans) := by
  obtain ⟨proof, checked⟩ := ArithmeticTransitivity.ltTrans
  exact ⟨proof, checked.mono full_history.monotone⟩

end VibeMath.Research.ArithmeticPositiveOne
