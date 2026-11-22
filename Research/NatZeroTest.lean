import Research.ArithmeticTrichotomy

/-! A proposition-valued zero test, with computation proved from the admitted
natural-number recursor. This is ordinary definition admission, not a new
inductive rule or arithmetic axiom. -/

open Lean4Lean

namespace VibeMath.Research.NatZeroTest

open NativeDeclarationData NatOrderProofs LogicalAdmission BetaTyping

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A computational discriminator for the two natural-number constructors. -/
def isZero (n : Nat) : Prop :=
  @Nat.rec (fun _ => Prop) True (fun _ _ => False) n

/-- The exact native definition body, checked separately below. -/
def declaration : VDefVal := nativeDefinition% VibeMath.Research.NatZeroTest.isZero

/-- The core zero test applied to a natural number. -/
def test (n : VExpr) : VExpr := .app (.const declaration.name []) n
/-- The constant proposition universe, used as the recursion motive. -/
def motive : VExpr := .lam number (.sort .zero)
/-- The successor branch always returns the empty proposition. -/
def branch : VExpr := .lam number (.lam (.sort .zero) (.const ``False []))
/-- The unfolded computation of the zero test. -/
def computation (n : VExpr) : VExpr := NatRecursorReduction.recursorAt (.succ .zero)
  motive (.const ``True []) branch n

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (trueLookup : env.constants ``True = some trueConstant)
    (falseLookup : env.constants ``False = some falseConstant)

include nat in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup trueLookup falseLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by beta_type

include nat zeroLookup succ recLookup trueLookup falseLookup in
theorem unfold_rule {Γ : List VExpr} {n : VExpr}
    (equation : env.defeqs declaration.toDefEq) (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (test n) (computation n) (.sort .zero) := by
  have hδ : env.IsDefEq 0 Γ (.const declaration.name []) declaration.value declaration.type :=
    .extra equation (ls := []) (by simp) rfl
  simpa [test, computation, NatRecursorReduction.recursorAt, motive, branch, number,
    VExpr.inst, VExpr.instVar] using apply_lambda_right hδ (by beta_type) hn

include nat zeroLookup succ recLookup trueLookup falseLookup in
theorem zero_rule {Γ : List VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 0)) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation) :
    env.IsDefEq 0 Γ (test (.const ``Nat.zero [])) (.const ``True []) (.sort .zero) := by
  have hrec := NatRecursorReduction.zero_rule nat zeroLookup succ recLookup
    (u := .succ .zero) (m := motive) (z := .const ``True []) (s := branch)
    ordered contextWF recEquation (by decide) (by beta_type) (by beta_type) (by beta_type)
  have ht : env.IsDefEq 0 Γ (.app motive (.const ``Nat.zero [])) (.sort .zero)
      (.sort (.succ .zero)) := by beta_defeq
  exact (unfold_rule nat zeroLookup succ recLookup trueLookup falseLookup equation
    (by beta_type)).trans (convert_eq hrec ht)

include nat zeroLookup succ recLookup trueLookup falseLookup in
theorem succ_rule {Γ : List VExpr} {n : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 0)) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (test (successor n)) (.const ``False []) (.sort .zero) := by
  have hs : env.HasType 0 Γ (successor n) number :=
    by simpa [successor, number, VExpr.inst] using
      VEnv.HasType.app (B := number) (by beta_type : env.HasType 0 Γ
        (.const ``Nat.succ []) (.forallE number number)) hn
  have hrec := NatRecursorReduction.succ_rule nat zeroLookup succ recLookup
    (u := .succ .zero) (m := motive) (z := .const ``True []) (s := branch)
    ordered contextWF recEquation (by decide) (by beta_type) (by beta_type) (by beta_type) hn
  have ht : env.IsDefEq 0 Γ (.app motive (successor n)) (.sort .zero)
      (.sort (.succ .zero)) := by
    simpa [motive, VExpr.inst] using
      VEnv.IsDefEq.beta (by beta_type : env.HasType 0 (number :: Γ)
        (.sort .zero) (.sort (.succ .zero))) hs
  have computation_typed : env.HasType 0 Γ (computation n) (.sort .zero) :=
    (unfold_rule nat zeroLookup succ recLookup trueLookup falseLookup equation hn).hasType.2
  have firstBeta : env.IsDefEq 0 Γ (.app branch n)
      (.lam (.sort .zero) (.const ``False [])) (.forallE (.sort .zero) (.sort .zero)) :=
    by simpa [branch, VExpr.inst] using
      VEnv.IsDefEq.beta (by beta_type : env.HasType 0 (number :: Γ)
        (.lam (.sort .zero) (.const ``False []))
        (.forallE (.sort .zero) (.sort .zero))) hn
  have branchBeta : env.IsDefEq 0 Γ (.app (.app branch n) (computation n))
      (.const ``False []) (.sort .zero) :=
    (VEnv.IsDefEq.appDF firstBeta computation_typed).trans
      (VEnv.IsDefEq.beta (by beta_type) computation_typed)
  exact (unfold_rule nat zeroLookup succ recLookup trueLookup falseLookup equation hs).trans
    ((convert_eq hrec ht).trans branchBeta)

/-- The zero test accepts zero. -/
theorem accepts_zero : isZero Nat.zero := True.intro

/-- The zero test rejects every successor. -/
theorem rejects_successor (n : Nat) (h : isZero (Nat.succ n)) : False := h

/-- Proof syntax for acceptance, including its computational type conversion. -/
def acceptance : VDefVal := nativeTheorem% VibeMath.Research.NatZeroTest.accepts_zero
/-- Proof syntax for rejection, including its computational type conversion. -/
def rejection : VDefVal := nativeTheorem% VibeMath.Research.NatZeroTest.rejects_successor

variable (testLookup : env.constants declaration.name = some declaration.toVConstant)
    (introLookup : env.constants ``True.intro = some trueIntroConstant)

include zeroLookup testLookup in
theorem acceptance_header : acceptance.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup trueLookup falseLookup introLookup in
theorem acceptance_body (ordered : env.Ordered) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation) :
    env.HasType acceptance.uvars [] acceptance.value acceptance.type :=
  convert (by beta_type)
    (zero_rule nat zeroLookup succ recLookup trueLookup falseLookup (Γ := [])
      ordered trivial equation recEquation).symm

include nat succ testLookup falseLookup in
theorem rejection_header : rejection.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup trueLookup falseLookup testLookup in
theorem rejection_body (ordered : env.Ordered) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType rejection.uvars [] rejection.value rejection.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)
  exact convert (by beta_type)
    (succ_rule nat zeroLookup succ recLookup trueLookup falseLookup ordered
      ⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩ equation recEquation (by beta_type))

/-- The finite environment after checking the definition. -/
def definitionObjects : List VObject :=
  DefinitionAdmission.output ArithmeticTrichotomy.objects declaration
/-- The zero acceptance proof has its body checked before admission. -/
def acceptanceObjects : List VObject := OpaqueAdmission.output definitionObjects acceptance
/-- The final environment also contains checked successor rejection. -/
def objects : List VObject := OpaqueAdmission.output acceptanceObjects rejection

theorem definition_step : SafeAdmission.Step
    (FiniteCertificates.environment ArithmeticTrichotomy.objects)
    (.def declaration) (FiniteCertificates.environment definitionObjects) :=
  DefinitionAdmission.step _ _ (header rfl) (body rfl rfl rfl rfl rfl rfl) rfl

theorem definition_ordered : (FiniteCertificates.environment definitionObjects).Ordered :=
  definition_step.ordered ArithmeticTrichotomy.base_ordered

theorem acceptance_step : SafeAdmission.Step (FiniteCertificates.environment definitionObjects)
    (.opaque acceptance) (FiniteCertificates.environment acceptanceObjects) :=
  OpaqueAdmission.step _ _ (acceptance_header rfl rfl)
    (acceptance_body rfl rfl rfl rfl rfl rfl rfl definition_ordered (by decide) (by decide)) rfl

theorem rejection_step : SafeAdmission.Step (FiniteCertificates.environment acceptanceObjects)
    (.opaque rejection) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (rejection_header rfl rfl rfl rfl)
    (rejection_body rfl rfl rfl rfl rfl rfl rfl (acceptance_step.ordered definition_ordered)
      (by decide) (by decide)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticTrichotomy.objects)
    [.def declaration, .opaque acceptance, .opaque rejection] (FiniteCertificates.environment objects) :=
  .cons definition_step (.cons acceptance_step (.cons rejection_step .nil))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticTrichotomy.base_ordered

end VibeMath.Research.NatZeroTest
