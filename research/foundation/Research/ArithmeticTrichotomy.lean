import Research.ArithmeticPositiveOne

/-! Trichotomy of native natural-number order, built from checked induction,
successor monotonicity, equality congruence, and the earlier zero-order witnesses. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticTrichotomy

open NativeDeclarationData NatOrderProofs LogicalAdmission BetaTyping

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Strict order is preserved by successor. -/
theorem strict_successor (n m : Nat) (h : Nat.lt n m) : Nat.lt (Nat.succ n) (Nat.succ m) :=
  ArithmeticSuccessorOrder.succ_le_succ (Nat.succ n) m h

/-- Zero is either smaller than, or equal to, the other natural number. -/
theorem zero_case (m : Nat) : Nat.lt Nat.zero m ∨ Eq Nat.zero m ∨ Nat.lt m Nat.zero :=
  @Or.elim (Eq Nat.zero m) (Nat.lt Nat.zero m)
    (Nat.lt Nat.zero m ∨ Eq Nat.zero m ∨ Nat.lt m Nat.zero)
    (ArithmeticOrderBase.zero_le m)
    (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)

/-- Each branch of trichotomy is preserved when both arguments take a successor. -/
theorem successor_case (n m : Nat) (h : Nat.lt n m ∨ Eq n m ∨ Nat.lt m n) :
    Nat.lt (Nat.succ n) (Nat.succ m) ∨ Eq (Nat.succ n) (Nat.succ m) ∨
      Nat.lt (Nat.succ m) (Nat.succ n) :=
  @Or.elim (Nat.lt n m) (Eq n m ∨ Nat.lt m n)
    (Nat.lt (Nat.succ n) (Nat.succ m) ∨ Eq (Nat.succ n) (Nat.succ m) ∨
      Nat.lt (Nat.succ m) (Nat.succ n)) h
    (fun h => Or.inl (strict_successor n m h))
    (fun rest => @Or.elim (Eq n m) (Nat.lt m n)
      (Nat.lt (Nat.succ n) (Nat.succ m) ∨ Eq (Nat.succ n) (Nat.succ m) ∨
        Nat.lt (Nat.succ m) (Nat.succ n)) rest
      (fun e => Or.inr (Or.inl (congrArg Nat.succ e)))
      (fun h => Or.inr (Or.inr (strict_successor m n h))))

/-- Two nested natural-number inductions reduce comparison to zero and successor cases. -/
theorem trichotomy (n m : Nat) : Nat.lt n m ∨ Eq n m ∨ Nat.lt m n :=
  @Nat.rec (fun n => ∀ m, Nat.lt n m ∨ Eq n m ∨ Nat.lt m n) zero_case
    (fun n ih m => @Nat.rec
      (fun m => Nat.lt (Nat.succ n) m ∨ Eq (Nat.succ n) m ∨ Nat.lt m (Nat.succ n))
      (Or.inr (Or.inr (ArithmeticOrderBase.zero_lt_succ n)))
      (fun m _ => successor_case n m (ih m)) m) n m

/-- Exported proof syntax for strict successor monotonicity. -/
def strict : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTrichotomy.strict_successor
/-- Exported proof syntax for the zero case. -/
def zeroCase : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTrichotomy.zero_case
/-- Exported proof syntax for preservation of all three comparison cases. -/
def successorCase : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTrichotomy.successor_case
/-- Exported proof syntax for the exact arithmetic sentence. -/
def comparison : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTrichotomy.trichotomy

theorem comparison_type : comparison.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTri := rfl

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (eqLookup : env.constants ``Eq = some eqConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (elimLookup : env.constants ``Or.elim = some ⟨0, PropositionalRules.orElimType⟩)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)
    (monotoneLookup : env.constants ArithmeticSuccessorOrder.declaration.name =
      some ArithmeticSuccessorOrder.declaration.toVConstant)
    (zeroLeLookup : env.constants ArithmeticOrderBase.zeroLeProof.name =
      some ArithmeticOrderBase.zeroLeProof.toVConstant)
    (positivityLookup : env.constants ArithmeticOrderBase.positivity.name =
      some ArithmeticOrderBase.positivity.toVConstant)
    (strictLookup : env.constants strict.name = some strict.toVConstant)
    (zeroCaseLookup : env.constants zeroCase.name = some zeroCase.toVConstant)
    (successorCaseLookup : env.constants successorCase.name = some successorCase.toVConstant)

include nat succ ltLookup in
theorem strict_header : strict.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup ltLookup monotoneLookup in
theorem strict_body (ordered : env.Ordered)
    (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType strict.uvars [] strict.value strict.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  let Γ := [lt (.bvar 1) (.bvar 0), number, number]
  have hh : env.HasType 0 Γ (.bvar 0) (le (successor (.bvar 2)) (.bvar 1)) :=
    convert (by beta_type)
      (unfold_lt nat succ leLookup ordered equation (by beta_type) (by beta_type))
  have hf : env.HasType 0 Γ
      (.app (.app (.const ArithmeticSuccessorOrder.declaration.name [])
        (successor (.bvar 2))) (.bvar 1))
      (.forallE (le (successor (.bvar 2)) (.bvar 1))
        (le (successor (successor (.bvar 3))) (successor (.bvar 2)))) := by beta_type
  exact convert (VEnv.HasType.app hf hh)
    (unfold_lt nat succ leLookup ordered equation (by beta_type) (by beta_type)).symm

include nat zeroLookup ltLookup eqLookup orLookup in
theorem zero_header : zeroCase.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup ltLookup eqLookup orLookup inlLookup inrLookup elimLookup zeroLeLookup in
theorem zero_body : env.HasType zeroCase.uvars [] zeroCase.value zeroCase.type := by beta_type

include nat succ ltLookup eqLookup orLookup in
theorem successor_header : successorCase.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ ltLookup eqLookup orLookup inlLookup inrLookup elimLookup congrLookup strictLookup in
theorem successor_body :
    env.HasType successorCase.uvars [] successorCase.value successorCase.type := by beta_type

include nat ltLookup eqLookup orLookup in
theorem comparison_header : comparison.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup ltLookup eqLookup orLookup inrLookup
    positivityLookup zeroCaseLookup successorCaseLookup in
theorem comparison_body : env.HasType comparison.uvars [] comparison.value comparison.type := by
  beta_type

/-- Check strict successor monotonicity before making its theorem available. -/
def strictObjects : List VObject := OpaqueAdmission.output ArithmeticPositiveOne.objects strict
/-- Check the zero comparison case. -/
def zeroObjects : List VObject := OpaqueAdmission.output strictObjects zeroCase
/-- Check comparison preservation by successor. -/
def successorObjects : List VObject := OpaqueAdmission.output zeroObjects successorCase
/-- The final environment contains the body-checked trichotomy witness. -/
def objects : List VObject := OpaqueAdmission.output successorObjects comparison

theorem strict_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticPositiveOne.objects)
    (.opaque strict) (FiniteCertificates.environment strictObjects) :=
  OpaqueAdmission.step _ _ (strict_header rfl rfl rfl)
    (strict_body rfl rfl rfl rfl rfl ArithmeticPositiveOne.base_ordered (by decide)) rfl

theorem zero_step : SafeAdmission.Step (FiniteCertificates.environment strictObjects)
    (.opaque zeroCase) (FiniteCertificates.environment zeroObjects) :=
  OpaqueAdmission.step _ _ (zero_header rfl rfl rfl rfl rfl)
    (zero_body rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem successor_step : SafeAdmission.Step (FiniteCertificates.environment zeroObjects)
    (.opaque successorCase) (FiniteCertificates.environment successorObjects) :=
  OpaqueAdmission.step _ _ (successor_header rfl rfl rfl rfl rfl)
    (successor_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem comparison_step : SafeAdmission.Step (FiniteCertificates.environment successorObjects)
    (.opaque comparison) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (comparison_header rfl rfl rfl rfl)
    (comparison_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticPositiveOne.objects)
    [.opaque strict, .opaque zeroCase, .opaque successorCase, .opaque comparison]
    (FiniteCertificates.environment objects) :=
  .cons strict_step (.cons zero_step (.cons successor_step (.cons comparison_step .nil)))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticPositiveOne.base_ordered

/-- A fifth arithmetic base witness, with exactly Foundation's translated type. -/
theorem ltTri : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTri) := by
  refine ⟨.const comparison.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const comparison.name [])
      (comparison.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← comparison_type]
  simpa [comparison, VExpr.instL, VLevel.inst] using hc

private theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticPositiveOne.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono history.monotone⟩

/-- The earlier zero-order witness remains available. -/
theorem zeroLe : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) :=
  previous ArithmeticPositiveOne.zeroLe

/-- The earlier positivity witness remains available. -/
theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) :=
  previous ArithmeticPositiveOne.zeroLtOne

/-- The earlier transitivity witness remains available. -/
theorem ltTrans : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTrans) :=
  previous ArithmeticPositiveOne.ltTrans

/-- The earlier positive-one witness remains available. -/
theorem oneLeOfZeroLt : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.oneLeOfZeroLt) :=
  previous ArithmeticPositiveOne.oneLeOfZeroLt

end VibeMath.Research.ArithmeticTrichotomy
