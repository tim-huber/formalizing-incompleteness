import Research.ArithmeticOrderBase

/-! Checked transitivity of the native inductive order, followed by the
strict-order transitivity sentence in the arithmetic translation. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticTransitivity

open NativeDeclarationData LogicalAdmission NatOrderProofs BetaTyping

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem le_trans (n m k : Nat) (hnm : Nat.le n m) (hmk : Nat.le m k) : Nat.le n k :=
  @Nat.le.rec m (fun k _ => Nat.le n k) hnm
    (fun {k} _ ih => @Nat.le.step n k ih) k hmk

theorem strict_trans (x y z : Nat) (hxy : Nat.lt x y) (hyz : Nat.lt y z) : Nat.lt x z :=
  le_trans (Nat.succ x) (Nat.succ y) z (@Nat.le.step (Nat.succ x) y hxy) hyz

theorem implication_nnf (p q r : Prop) (f : p → q → r)
    (hp : p ∨ (p → False)) (hq : q ∨ (q → False)) :
    ((p → False) ∨ (q → False)) ∨ r :=
  @Or.elim p (p → False) (((p → False) ∨ (q → False)) ∨ r) hp
    (fun h => @Or.elim q (q → False) (((p → False) ∨ (q → False)) ∨ r) hq
      (fun h' => Or.inr (f h h')) (fun hn => Or.inl (Or.inr hn)))
    (fun hn => Or.inl (Or.inl hn))

theorem transitivity_nnf (x y z : Nat) :
    ((Nat.lt x y → False) ∨ (Nat.lt y z → False)) ∨ Nat.lt x z :=
  implication_nnf (Nat.lt x y) (Nat.lt y z) (Nat.lt x z)
    (strict_trans x y z) (Classical.em (Nat.lt x y)) (Classical.em (Nat.lt y z))

/-- Core declaration data exported from `VibeMath.Research.ArithmeticTransitivity.strict_trans`. Its
header and body require separate admission proofs. -/
def strictTransitivity : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTransitivity.strict_trans
/-- Core declaration data exported from `VibeMath.Research.ArithmeticTransitivity.implication_nnf`.
Its header and body require separate admission proofs. -/
def implicationNNF : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTransitivity.implication_nnf
/-- Core declaration data exported from `VibeMath.Research.ArithmeticTransitivity.transitivity_nnf`.
Its header and body require separate admission proofs. -/
def transitivityNNF : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTransitivity.transitivity_nnf

theorem nnf_type : transitivityNNF.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTrans := rfl

/-- Core declaration data exported from `VibeMath.Research.ArithmeticTransitivity.le_trans`. Its
header and body require separate admission proofs. -/
def transitivity : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticTransitivity.le_trans

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (reflLeLookup : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (stepLeLookup : env.constants ``Nat.le.step = some NatLeAdmission.stepConstant)
    (recLeLookup : env.constants ``Nat.le.rec = some NatLeAdmission.recConstant)

include natLookup leLookup in
theorem header : transitivity.toVConstant.WF env := ⟨_, by beta_type⟩

/-- The local context for order transitivity: the two inequality proofs are newest, followed by the
three natural-number variables. -/
def context : List VExpr :=
  [le (.bvar 2) (.bvar 1), le (.bvar 2) (.bvar 1), number, number, number]
/-- The `Nat.le` induction motive that propagates an earlier lower bound along a second inequality. -/
def motive : VExpr := .lam number (.lam (le (.bvar 4) (.bvar 0)) (le (.bvar 6) (.bvar 1)))
/-- The transitivity induction step, extending the accumulated inequality with `Nat.le.step`. -/
def stepValue : VExpr := .lam number (.lam (le (.bvar 4) (.bvar 0))
  (.lam (le (.bvar 6) (.bvar 1))
    (.app (.app (.app (.const ``Nat.le.step []) (.bvar 7)) (.bvar 2)) (.bvar 0))))
/-- The dependent type of `stepValue`, including the current endpoint, inequality evidence, and
induction hypothesis. -/
def stepType : VExpr := .forallE number (.forallE (le (.bvar 4) (.bvar 0))
  (.forallE (.app (.app motive.lift.lift (.bvar 1)) (.bvar 0))
    (.app (.app motive.lift.lift.lift (successor (.bvar 2)))
      (.app (.app (.app (.const ``Nat.le.step []) (.bvar 6)) (.bvar 2)) (.bvar 1)))))

include natLookup succLookup leLookup stepLeLookup in
theorem step_typed : env.HasType 0 context stepValue stepType := by
  have raw : env.HasType 0 context stepValue
      (.forallE number (.forallE (le (.bvar 4) (.bvar 0))
        (.forallE (le (.bvar 6) (.bvar 1)) (le (.bvar 7) (successor (.bvar 2)))))) := by beta_type
  refine convert (u := .zero) raw ?_
  refine forall_prop_eq (u := .succ .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) ?_ ?_
  · apply VEnv.IsDefEq.symm
    have firstBeta : env.IsDefEq 0 (le (.bvar 4) (.bvar 0) :: number :: context)
        (.app motive.lift.lift (.bvar 1))
        (.lam (le (.bvar 5) (.bvar 1)) (le (.bvar 7) (.bvar 2)))
        (.forallE (le (.bvar 5) (.bvar 1)) (.sort .zero)) := by
      refine VEnv.IsDefEq.beta (B := .forallE (le (.bvar 6) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> beta_type
    refine (VEnv.IsDefEq.appDF firstBeta (by beta_type)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  · apply VEnv.IsDefEq.symm
    have firstBeta : env.IsDefEq 0
        (le (.bvar 6) (.bvar 1) :: le (.bvar 4) (.bvar 0) :: number :: context)
        (.app motive.lift.lift.lift (successor (.bvar 2)))
        (.lam (le (.bvar 6) (successor (.bvar 2))) (le (.bvar 8) (successor (.bvar 3))))
        (.forallE (le (.bvar 6) (successor (.bvar 2))) (.sort .zero)) := by
      refine VEnv.IsDefEq.beta (B := .forallE (le (.bvar 7) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> beta_type
    refine (VEnv.IsDefEq.appDF firstBeta (by beta_type)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

include natLookup succLookup leLookup reflLeLookup stepLeLookup recLeLookup in
theorem body : env.HasType transitivity.uvars [] transitivity.value transitivity.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 context (.const ``Nat.le.rec [])
      (NatLeAdmission.recConstant.type.instL []) := by beta_type
  have hn := VEnv.HasType.app (a := .bvar 3) hc (by beta_type)
  have hm := VEnv.HasType.app (a := motive) hn (by beta_type)
  have baseBeta : env.IsDefEq 0 context
      (.app motive (.bvar 3))
      (.lam (le (.bvar 3) (.bvar 3)) (le (.bvar 5) (.bvar 4)))
      (.forallE (le (.bvar 3) (.bvar 3)) (.sort .zero)) := by
    refine VEnv.IsDefEq.beta (B := .forallE (le (.bvar 4) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> beta_type
  have baseEq : env.IsDefEq 0 context
      (.app (.app motive (.bvar 3)) (.app (.const ``Nat.le.refl []) (.bvar 3)))
      (le (.bvar 4) (.bvar 3)) (.sort .zero) := by
    refine (VEnv.IsDefEq.appDF baseBeta (by beta_type)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  have hz := VEnv.HasType.app (a := .bvar 1) hm (convert (by beta_type) baseEq.symm)
  have hs := VEnv.HasType.app hz (step_typed natLookup succLookup leLookup stepLeLookup)
  have hk := VEnv.HasType.app (a := .bvar 2) hs (by beta_type)
  have hh := VEnv.HasType.app (a := .bvar 0) hk (by beta_type)
  have finalBeta : env.IsDefEq 0 context (.app motive (.bvar 2))
      (.lam (le (.bvar 3) (.bvar 2)) (le (.bvar 5) (.bvar 3)))
      (.forallE (le (.bvar 3) (.bvar 2)) (.sort .zero)) := by
    refine VEnv.IsDefEq.beta (B := .forallE (le (.bvar 4) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> beta_type
  refine convert (u := .zero) hh ?_
  refine (VEnv.IsDefEq.appDF finalBeta (by beta_type)).trans ?_
  refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

variable (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (transLookup : env.constants transitivity.name = some transitivity.toVConstant)
    (strictLookup : env.constants strictTransitivity.name = some strictTransitivity.toVConstant)
    (falseLookup : env.constants ``False = some falseConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (elimLookup : env.constants ``Or.elim = some ⟨0, PropositionalRules.orElimType⟩)
    (nnfLookup : env.constants implicationNNF.name = some implicationNNF.toVConstant)

include natLookup ltLookup in
theorem strict_header : strictTransitivity.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup succLookup leLookup stepLeLookup ltLookup transLookup in
theorem strict_body (ordered : env.Ordered) (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType strictTransitivity.uvars [] strictTransitivity.value strictTransitivity.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  let Γ := [lt (.bvar 2) (.bvar 1), lt (.bvar 2) (.bvar 1), number, number, number]
  have hx : env.HasType 0 Γ (.bvar 1) (le (successor (.bvar 4)) (.bvar 3)) :=
    convert (by beta_type) (unfold_lt natLookup succLookup leLookup ordered equation (by beta_type) (by beta_type))
  have hy : env.HasType 0 Γ (.bvar 0) (le (successor (.bvar 3)) (.bvar 2)) :=
    convert (by beta_type) (unfold_lt natLookup succLookup leLookup ordered equation (by beta_type) (by beta_type))
  have stepFn : env.HasType 0 Γ
      (.app (.app (.const ``Nat.le.step []) (successor (.bvar 4))) (.bvar 3))
      (.forallE (le (successor (.bvar 4)) (.bvar 3)) (le (successor (.bvar 5)) (successor (.bvar 4)))) := by beta_type
  have hs := VEnv.HasType.app stepFn hx
  have transFn : env.HasType 0 Γ
      (.app (.app (.app (.const transitivity.name []) (successor (.bvar 4)))
        (successor (.bvar 3))) (.bvar 2))
      (.forallE (le (successor (.bvar 4)) (successor (.bvar 3)))
        (.forallE (le (successor (.bvar 4)) (.bvar 3)) (le (successor (.bvar 6)) (.bvar 4)))) := by beta_type
  exact convert (VEnv.HasType.app (VEnv.HasType.app transFn hs) hy)
    (unfold_lt natLookup succLookup leLookup ordered equation (by beta_type) (by beta_type)).symm

include falseLookup orLookup in
theorem implication_header : implicationNNF.toVConstant.WF env := ⟨_, by beta_type⟩

include falseLookup orLookup inlLookup inrLookup elimLookup in
theorem implication_body : env.HasType implicationNNF.uvars [] implicationNNF.value implicationNNF.type := by
  beta_type

include natLookup ltLookup falseLookup orLookup in
theorem nnf_header : transitivityNNF.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup ltLookup strictLookup nnfLookup in
theorem nnf_body (S : PropositionalRules.Signature env) :
    env.HasType transitivityNNF.uvars [] transitivityNNF.value transitivityNNF.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 [number, number, number] (.const implicationNNF.name [])
      (implicationNNF.type.instL []) := by beta_type
  have hp := VEnv.HasType.app (a := lt (.bvar 2) (.bvar 1)) hc (by beta_type)
  have hq := VEnv.HasType.app (a := lt (.bvar 1) (.bvar 0)) hp (by beta_type)
  have hr := VEnv.HasType.app (a := lt (.bvar 2) (.bvar 0)) hq (by beta_type)
  have hf := VEnv.HasType.app (a := .app (.app (.app (.const strictTransitivity.name []) (.bvar 2)) (.bvar 1)) (.bvar 0)) hr (by beta_type)
  have hemP := S.excluded_middle (p := lt (.bvar 2) (.bvar 1)) (Γ := [number, number, number]) (by beta_type)
  have hemQ := S.excluded_middle (p := lt (.bvar 1) (.bvar 0)) (Γ := [number, number, number]) (by beta_type)
  exact VEnv.HasType.app (VEnv.HasType.app hf hemP) hemQ

/-- Extend `ArithmeticOrderBase.objects` with the opaque constant `transitivity`, without adding a
reduction equation. -/
def transObjects : List VObject := OpaqueAdmission.output ArithmeticOrderBase.objects transitivity
/-- Extend `transObjects` with the opaque constant `strictTransitivity`, without adding a reduction
equation. -/
def strictObjects : List VObject := OpaqueAdmission.output transObjects strictTransitivity
/-- Extend `strictObjects` with the opaque constant `implicationNNF`, without adding a reduction
equation. -/
def implicationObjects : List VObject := OpaqueAdmission.output strictObjects implicationNNF
/-- Extend `implicationObjects` with the opaque constant `transitivityNNF`, without adding a
reduction equation. -/
def objects : List VObject := OpaqueAdmission.output implicationObjects transitivityNNF

theorem trans_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticOrderBase.objects)
    (.opaque transitivity) (FiniteCertificates.environment transObjects) :=
  OpaqueAdmission.step _ _ (header rfl rfl) (body rfl rfl rfl rfl rfl rfl) rfl

theorem strict_step : SafeAdmission.Step (FiniteCertificates.environment transObjects)
    (.opaque strictTransitivity) (FiniteCertificates.environment strictObjects) :=
  OpaqueAdmission.step _ _ (strict_header rfl rfl)
    (strict_body rfl rfl rfl rfl rfl rfl (trans_step.ordered ArithmeticOrderBase.base_ordered) (by decide)) rfl

theorem implication_step : SafeAdmission.Step (FiniteCertificates.environment strictObjects)
    (.opaque implicationNNF) (FiniteCertificates.environment implicationObjects) :=
  OpaqueAdmission.step _ _ (implication_header rfl rfl) (implication_body rfl rfl rfl rfl rfl) rfl

theorem nnf_step : SafeAdmission.Step (FiniteCertificates.environment implicationObjects)
    (.opaque transitivityNNF) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (nnf_header rfl rfl rfl rfl)
    (nnf_body rfl rfl rfl rfl
      (ClassicalBase.logic.mono (VEnv.LE.trans ArithmeticOrderBase.history.monotone
        (VEnv.LE.trans trans_step.monotone (VEnv.LE.trans strict_step.monotone implication_step.monotone))))) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticOrderBase.objects)
    [.opaque transitivity, .opaque strictTransitivity, .opaque implicationNNF, .opaque transitivityNNF]
    (FiniteCertificates.environment objects) :=
  .cons trans_step (.cons strict_step (.cons implication_step (.cons nnf_step .nil)))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered := history.ordered ArithmeticOrderBase.base_ordered

theorem ltTrans : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTrans) := by
  refine ⟨.const transitivityNNF.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const transitivityNNF.name [])
      (transitivityNNF.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← nnf_type]
  simpa [transitivityNNF, VExpr.instL, VLevel.inst] using hc

theorem zeroLe : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) :=
  ArithmeticOrderBase.zeroLe_of_extension history.monotone

theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) := by
  obtain ⟨proof, checked⟩ := ArithmeticOrderBase.zeroLtOne
  exact ⟨proof, VEnv.HasType.mono history.monotone checked⟩

end VibeMath.Research.ArithmeticTransitivity
