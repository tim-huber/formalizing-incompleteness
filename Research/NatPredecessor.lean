import Research.NatZeroTest

/-! A primitive-recursive predecessor, with its two computation equations
proved inside the core from the admitted Nat recursor equations. -/

open Lean4Lean

namespace VibeMath.Research.NatPredecessor

open NativeDeclarationData NatOrderProofs BetaTyping

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Return zero at zero, and the preceding natural number at a successor. -/
def predecessor (n : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) Nat.zero (fun n _ => n) n

/-- The exact native definition body, checked separately below. -/
def declaration : VDefVal := nativeDefinition% VibeMath.Research.NatPredecessor.predecessor

/-- Apply the predecessor in core syntax. -/
def pred (n : VExpr) : VExpr := .app (.const declaration.name []) n
/-- The constant natural-number recursion motive. -/
def motive : VExpr := .lam number number
/-- The successor branch returns its index, ignoring the recursive result. -/
def branch : VExpr := .lam number (.lam number (.bvar 1))
/-- The unfolded predecessor computation. -/
def computation (n : VExpr) : VExpr := NatRecursorReduction.recursorAt (.succ .zero)
  motive (.const ``Nat.zero []) branch n

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)

include nat in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by beta_type

include nat zeroLookup succ recLookup in
theorem unfold_rule {Γ : List VExpr} {n : VExpr}
    (equation : env.defeqs declaration.toDefEq) (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (pred n) (computation n) number := by
  have hδ : env.IsDefEq 0 Γ (.const declaration.name []) declaration.value declaration.type :=
    .extra equation (ls := []) (by simp) rfl
  simpa [pred, computation, NatRecursorReduction.recursorAt, motive, branch, number,
    VExpr.inst, VExpr.instVar] using apply_lambda_right hδ (by beta_type) hn

include nat zeroLookup succ recLookup in
theorem zero_rule {Γ : List VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 0)) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation) :
    env.IsDefEq 0 Γ (pred (.const ``Nat.zero [])) (.const ``Nat.zero []) number := by
  have hrec := NatRecursorReduction.zero_rule nat zeroLookup succ recLookup
    (u := .succ .zero) (m := motive) (z := .const ``Nat.zero []) (s := branch)
    ordered contextWF recEquation (by decide) (by beta_type) (by beta_type) (by beta_type)
  have ht : env.IsDefEq 0 Γ (.app motive (.const ``Nat.zero [])) number
      (.sort (.succ .zero)) := by beta_defeq
  exact (unfold_rule nat zeroLookup succ recLookup equation
    (by beta_type)).trans (convert_eq hrec ht)

include nat zeroLookup succ recLookup in
theorem succ_rule {Γ : List VExpr} {n : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 0)) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (pred (successor n)) n number := by
  have hs : env.HasType 0 Γ (successor n) number := by
    simpa [successor, number, VExpr.inst] using
      VEnv.HasType.app (B := number) (by beta_type : env.HasType 0 Γ
        (.const ``Nat.succ []) (.forallE number number)) hn
  have hrec := NatRecursorReduction.succ_rule nat zeroLookup succ recLookup
    (u := .succ .zero) (m := motive) (z := .const ``Nat.zero []) (s := branch)
    ordered contextWF recEquation (by decide) (by beta_type) (by beta_type) (by beta_type) hn
  have ht : env.IsDefEq 0 Γ (.app motive (successor n)) number (.sort (.succ .zero)) := by
    simpa [motive, number, VExpr.inst] using
      VEnv.IsDefEq.beta (by beta_type : env.HasType 0 (number :: Γ) number (.sort (.succ .zero))) hs
  have computation_typed : env.HasType 0 Γ (computation n) number :=
    (unfold_rule nat zeroLookup succ recLookup equation hn).hasType.2
  have firstBeta : env.IsDefEq 0 Γ (.app branch n)
      (.lam number n.lift) (.forallE number number) := by
    simpa [branch, number, VExpr.inst, VExpr.instVar] using
      VEnv.IsDefEq.beta (by beta_type : env.HasType 0 (number :: Γ)
        (.lam number (.bvar 1)) (.forallE number number)) hn
  have lifted : env.HasType 0 (number :: Γ) n.lift number := by
    simpa [VExpr.liftN, number, liftVar, ← VExpr.lift_eq_lift'] using
      hn.weakN ordered (.zero [number])
  have secondBeta : env.IsDefEq 0 Γ (.app (.lam number n.lift) (computation n)) n number := by
    simpa [number, VExpr.inst, VExpr.inst_lift] using VEnv.IsDefEq.beta lifted computation_typed
  exact (unfold_rule nat zeroLookup succ recLookup equation hs).trans
    ((convert_eq hrec ht).trans ((VEnv.IsDefEq.appDF firstBeta computation_typed).trans secondBeta))

/-- The predecessor of zero is zero, by computation. -/
theorem at_zero : Eq (predecessor Nat.zero) Nat.zero := @Eq.refl Nat Nat.zero
/-- The predecessor of a successor is its argument, by computation. -/
theorem at_successor (n : Nat) : Eq (predecessor (Nat.succ n)) n := @Eq.refl Nat n

/-- The equality witness at zero. -/
def zeroEquality : VDefVal := nativeTheorem% VibeMath.Research.NatPredecessor.at_zero
/-- The equality witness at a successor. -/
def succEquality : VDefVal := nativeTheorem% VibeMath.Research.NatPredecessor.at_successor

variable (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (reflLookup : env.constants ``Eq.refl = some LogicalAdmission.eqReflConstant)
    (predLookup : env.constants declaration.name = some declaration.toVConstant)

include nat eqLookup in
private theorem equality_congr_left {Γ : List VExpr} {a b c : VExpr}
    (hab : env.IsDefEq 0 Γ a b number) (hc : env.HasType 0 Γ c number) :
    env.IsDefEq 0 Γ (EqualityRules.natEq a c) (EqualityRules.natEq b c) (.sort .zero) := by
  have hf : env.HasType 0 Γ (.app (.const ``Eq [.succ .zero]) number)
      (.forallE number (.forallE number (.sort .zero))) := by beta_type
  exact VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hf hab) hc

include nat zeroLookup eqLookup predLookup in
theorem zero_header : zeroEquality.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup eqLookup reflLookup in
theorem zero_body (ordered : env.Ordered) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation) :
    env.HasType zeroEquality.uvars [] zeroEquality.value zeroEquality.type :=
  convert (by beta_type) (equality_congr_left nat eqLookup
    (zero_rule nat zeroLookup succ recLookup (Γ := []) ordered trivial equation recEquation).symm
    (by beta_type))

include nat succ eqLookup predLookup in
theorem succ_header : succEquality.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup eqLookup reflLookup in
theorem succ_body (ordered : env.Ordered) (equation : env.defeqs declaration.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType succEquality.uvars [] succEquality.value succEquality.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  exact convert (by beta_type) (equality_congr_left nat eqLookup
    (succ_rule nat zeroLookup succ recLookup (Γ := [number]) ordered ⟨trivial, _, by beta_type⟩
      equation recEquation (by beta_type)).symm (by beta_type))

/-- The finite environment after checking the predecessor definition. -/
def definitionObjects : List VObject := DefinitionAdmission.output NatZeroTest.objects declaration
/-- Admit the zero computation proof only after checking its body. -/
def zeroObjects : List VObject := OpaqueAdmission.output definitionObjects zeroEquality
/-- Admit the successor computation proof only after checking its body. -/
def objects : List VObject := OpaqueAdmission.output zeroObjects succEquality

theorem definition_step : SafeAdmission.Step (FiniteCertificates.environment NatZeroTest.objects)
    (.def declaration) (FiniteCertificates.environment definitionObjects) :=
  DefinitionAdmission.step _ _ (header rfl) (body rfl rfl rfl rfl) rfl

theorem definition_ordered : (FiniteCertificates.environment definitionObjects).Ordered :=
  definition_step.ordered NatZeroTest.base_ordered

theorem zero_step : SafeAdmission.Step (FiniteCertificates.environment definitionObjects)
    (.opaque zeroEquality) (FiniteCertificates.environment zeroObjects) :=
  OpaqueAdmission.step _ _ (zero_header rfl rfl rfl rfl)
    (zero_body rfl rfl rfl rfl rfl rfl definition_ordered (by decide) (by decide)) rfl

theorem succ_step : SafeAdmission.Step (FiniteCertificates.environment zeroObjects)
    (.opaque succEquality) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (succ_header rfl rfl rfl rfl)
    (succ_body rfl rfl rfl rfl rfl rfl (zero_step.ordered definition_ordered)
      (by decide) (by decide)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment NatZeroTest.objects)
    [.def declaration, .opaque zeroEquality, .opaque succEquality]
    (FiniteCertificates.environment objects) :=
  .cons definition_step (.cons zero_step (.cons succ_step .nil))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered NatZeroTest.base_ordered

end VibeMath.Research.NatPredecessor
