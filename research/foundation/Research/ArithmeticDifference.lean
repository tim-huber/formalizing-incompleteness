import Research.ArithmeticAdditionOrder

/-! Construct bounded additive differences by induction on an inequality.
These witnesses will supply the final addition axiom without subtraction or
any unproved arithmetic assumption. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticDifference

open NativeDeclarationData BetaTyping
open ArithmeticIrreflexivity (cast_back)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Zero is below every natural number, by natural induction. -/
theorem zero_bound (n : Nat) : Nat.le Nat.zero n :=
  @Nat.rec (fun n => Nat.le Nat.zero n) (@Nat.le.refl Nat.zero)
    (fun n ih => @Nat.le.step Nat.zero n ih) n

/-- A strict inequality also gives a non-strict inequality. -/
theorem weaken_strict (x y : Nat) (h : Nat.lt x y) : Nat.le x y :=
  ArithmeticTransitivity.le_trans x (Nat.succ x) y
    (@Nat.le.step x x (@Nat.le.refl x)) h

/-- Convert an inclusive bound into a strict bound at the successor. -/
theorem successor_bound (d y : Nat) (h : Nat.le d y) : Nat.lt d (Nat.succ y) :=
  ArithmeticSuccessorOrder.succ_le_succ d y h

/-- A difference at `y` grows by one when the endpoint grows by one. -/
theorem extend_difference (x y : Nat)
    (ih : ∃ d : Nat, Nat.le d y ∧ Eq (Nat.add x d) y) :
    ∃ d : Nat, Nat.le d (Nat.succ y) ∧ Eq (Nat.add x d) (Nat.succ y) :=
  @Exists.elim Nat (fun d => Nat.le d y ∧ Eq (Nat.add x d) y)
    (∃ d : Nat, Nat.le d (Nat.succ y) ∧ Eq (Nat.add x d) (Nat.succ y)) ih
    (fun d hd => @Exists.intro Nat
      (fun d => Nat.le d (Nat.succ y) ∧ Eq (Nat.add x d) (Nat.succ y)) (Nat.succ d)
      (@And.intro (Nat.le (Nat.succ d) (Nat.succ y))
        (Eq (Nat.add x (Nat.succ d)) (Nat.succ y))
        (ArithmeticSuccessorOrder.succ_le_succ d y (@And.left _ _ hd))
        (@EqualityCombinators.transitivity Nat (Nat.add x (Nat.succ d))
          (Nat.succ (Nat.add x d)) (Nat.succ y)
          (ArithmeticAdditionRecursion.addition_successor x d)
          (@congrArg Nat Nat (Nat.add x d) y Nat.succ (@And.right _ _ hd)))))

/-- Order induction constructs both the difference and its bound. -/
theorem difference (x y : Nat) (h : Nat.le x y) :
    ∃ d : Nat, Nat.le d y ∧ Eq (Nat.add x d) y :=
  NatLeInduction.induction x (fun y => ∃ d : Nat, Nat.le d y ∧ Eq (Nat.add x d) y)
    (@Exists.intro Nat (fun d => Nat.le d x ∧ Eq (Nat.add x d) x) Nat.zero
      (@And.intro (Nat.le Nat.zero x) (Eq (Nat.add x Nat.zero) x)
        (zero_bound x) (ArithmeticAdditionZero.addition_zero x)))
    (fun y _ ih => extend_difference x y ih) y h

/-- The difference is bounded by `y + 1`, exactly as in the source arithmetic sentence. -/
theorem bounded_difference (x y : Nat) (h : Nat.lt x y) :
    ∃ d : Nat, Nat.lt d (Nat.add y (Nat.succ Nat.zero)) ∧ Eq (Nat.add x d) y :=
  @Exists.elim Nat (fun d => Nat.le d y ∧ Eq (Nat.add x d) y)
    (∃ d : Nat, Nat.lt d (Nat.add y (Nat.succ Nat.zero)) ∧ Eq (Nat.add x d) y)
    (difference x y (weaken_strict x y h))
    (fun d hd => @Exists.intro Nat
      (fun d => Nat.lt d (Nat.add y (Nat.succ Nat.zero)) ∧ Eq (Nat.add x d) y) d
      (@And.intro (Nat.lt d (Nat.add y (Nat.succ Nat.zero))) (Eq (Nat.add x d) y)
        (cast_back (fun n => Nat.lt d n) (Nat.add y (Nat.succ Nat.zero)) (Nat.succ y)
          (Nat.add_one y) (successor_bound d y (@And.left _ _ hd)))
        (@And.right _ _ hd)))

/-- Exported zero bound. -/
def zeroBound : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticDifference.zero_bound
/-- Exported weakening of strict order. -/
def weakening : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticDifference.weaken_strict
/-- Exported successor bound. -/
def successorBound : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticDifference.successor_bound
/-- Exported construction of the next difference. -/
def extension : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticDifference.extend_difference
/-- Exported additive difference with an inclusive bound. -/
def differenceProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticDifference.difference
/-- Exported difference with the source arithmetic's strict bound. -/
def bounded : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticDifference.bounded_difference

/-- The predicate carried by the inclusive difference witness. -/
def predicate (x y : VExpr) : VExpr :=
  .lam NatOrderProofs.number (LeanSyntax.binary ``And
    (NatOrderProofs.le (.bvar 0) y.lift)
    (EqualityRules.eqApp (.succ .zero) NatOrderProofs.number
      (NatAddReduction.addition x.lift (.bvar 0)) y.lift))

/-- Existentially close a difference predicate. -/
def existsOf (p : VExpr) : VExpr := .app (.app (.const ``Exists [.succ .zero]) NatOrderProofs.number) p

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (reflLookup : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (stepLookup : env.constants ``Nat.le.step = some NatLeAdmission.stepConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (andLookup : env.constants ``And = some LogicalAdmission.andConstant)
    (andIntroLookup : env.constants ``And.intro = some LogicalAdmission.andIntroConstant)
    (andLeftLookup : env.constants ``And.left = some LogicalDefinitions.andLeft.toVConstant)
    (andRightLookup : env.constants ``And.right = some LogicalDefinitions.andRight.toVConstant)
    (existsLookup : env.constants ``Exists = some LogicalAdmission.existsConstant)
    (existsIntroLookup : env.constants ``Exists.intro = some LogicalAdmission.existsIntroConstant)
    (existsElimLookup : env.constants ``Exists.elim = some LogicalEliminators.existsElim.toVConstant)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)
    (eqTransLookup : env.constants EqualityCombinators.transitivityProof.name =
      some EqualityCombinators.transitivityProof.toVConstant)
    (castLookup : env.constants ArithmeticIrreflexivity.castBack.name =
      some ArithmeticIrreflexivity.castBack.toVConstant)
    (leTransLookup : env.constants ArithmeticTransitivity.transitivity.name =
      some ArithmeticTransitivity.transitivity.toVConstant)
    (succOrderLookup : env.constants ArithmeticSuccessorOrder.declaration.name =
      some ArithmeticSuccessorOrder.declaration.toVConstant)
    (inductionLookup : env.constants NatLeInduction.declaration.name =
      some NatLeInduction.declaration.toVConstant)
    (addZeroLookup : env.constants ArithmeticAdditionZero.witness.name =
      some ArithmeticAdditionZero.witness.toVConstant)
    (addSuccLookup : env.constants ArithmeticAdditionRecursion.witness.name =
      some ArithmeticAdditionRecursion.witness.toVConstant)
    (addOneLookup : env.constants ``Nat.add_one = some ArithmeticAdditionOne.declaration.toVConstant)
    (zeroBoundLookup : env.constants zeroBound.name = some zeroBound.toVConstant)
    (weakeningLookup : env.constants weakening.name = some weakening.toVConstant)
    (successorBoundLookup : env.constants successorBound.name = some successorBound.toVConstant)
    (extensionLookup : env.constants extension.name = some extension.toVConstant)
    (differenceLookup : env.constants differenceProof.name = some differenceProof.toVConstant)

include natLookup existsLookup in
/-- The native eliminator expects an eta-expanded predicate under `Exists`. -/
private theorem eta_predicate {Γ : List VExpr} {p : VExpr}
    (hp : env.HasType 0 Γ p (.forallE NatOrderProofs.number (.sort .zero))) :
    env.IsDefEq 0 Γ (existsOf p)
      (existsOf (.lam NatOrderProofs.number (.app p.lift (.bvar 0)))) (.sort .zero) := by
  have hex : env.HasType 0 Γ (.app (.const ``Exists [.succ .zero]) NatOrderProofs.number)
      (.forallE (.forallE NatOrderProofs.number (.sort .zero)) (.sort .zero)) := by beta_type
  exact (VEnv.IsDefEq.appDF hex (VEnv.IsDefEq.eta hp)).symm

include natLookup zeroLookup leLookup in
theorem zero_header : zeroBound.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup zeroLookup succLookup recLookup leLookup reflLookup stepLookup in
theorem zero_body : env.HasType zeroBound.uvars [] zeroBound.value zeroBound.type := by beta_type

include natLookup leLookup ltLookup in
theorem weakening_header : weakening.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup succLookup leLookup ltLookup reflLookup stepLookup leTransLookup in
theorem weakening_body (ordered : env.Ordered)
    (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType weakening.uvars [] weakening.value weakening.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  let number := NatOrderProofs.number
  let Γ := [NatOrderProofs.lt (.bvar 1) (.bvar 0), number, number]
  have hh : env.HasType 0 Γ (.bvar 0)
      (NatOrderProofs.le (NatOrderProofs.successor (.bvar 2)) (.bvar 1)) :=
    convert (by beta_type)
      (NatOrderProofs.unfold_lt natLookup succLookup leLookup ordered equation (by beta_type) (by beta_type))
  have hf : env.HasType 0 Γ
      (.app (.app (.app (.app (.const ArithmeticTransitivity.transitivity.name []) (.bvar 2))
        (NatOrderProofs.successor (.bvar 2))) (.bvar 1))
        (.app (.app (.app (.const ``Nat.le.step []) (.bvar 2)) (.bvar 2))
          (.app (.const ``Nat.le.refl []) (.bvar 2))))
      (.forallE (NatOrderProofs.le (NatOrderProofs.successor (.bvar 2)) (.bvar 1))
        (NatOrderProofs.le (.bvar 3) (.bvar 2))) := by beta_type
  exact VEnv.HasType.app hf hh

include natLookup succLookup leLookup ltLookup in
theorem successor_header : successorBound.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup succLookup leLookup succOrderLookup in
theorem successor_body (ordered : env.Ordered)
    (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType successorBound.uvars [] successorBound.value successorBound.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  exact convert (by beta_type)
    (NatOrderProofs.unfold_lt natLookup succLookup leLookup ordered equation (by beta_type) (by beta_type)).symm

include natLookup succLookup leLookup addLookup eqLookup andLookup existsLookup in
theorem extension_header : extension.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup succLookup leLookup addLookup eqLookup andLookup andIntroLookup
    andLeftLookup andRightLookup existsLookup existsIntroLookup existsElimLookup congrLookup
    eqTransLookup succOrderLookup addSuccLookup in
theorem extension_body : env.HasType extension.uvars [] extension.value extension.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  let number := NatOrderProofs.number
  let Γ := [existsOf (predicate (.bvar 1) (.bvar 0)), number, number]
  let p := predicate (.bvar 2) (.bvar 1)
  let q := existsOf (predicate (.bvar 2) (NatOrderProofs.successor (.bvar 1)))
  have hc : env.HasType 0 Γ (.const ``Exists.elim [.succ .zero])
      (LogicalEliminators.existsElim.type.instL [.succ .zero]) := by beta_type
  have hα := VEnv.HasType.app (a := number) hc (by beta_type)
  have hp := VEnv.HasType.app (a := p) hα (by beta_type)
  have hq := VEnv.HasType.app (a := q) hp (by beta_type)
  have he := VEnv.HasType.app (a := .bvar 0) hq
    (convert (by beta_type) (eta_predicate natLookup existsLookup (p := p) (by beta_type)))
  exact VEnv.HasType.app he (by beta_type)

include natLookup leLookup addLookup eqLookup andLookup existsLookup in
theorem difference_header : differenceProof.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup zeroLookup succLookup leLookup addLookup eqLookup andLookup andIntroLookup
    existsLookup existsIntroLookup inductionLookup addZeroLookup zeroBoundLookup extensionLookup in
theorem difference_body :
    env.HasType differenceProof.uvars [] differenceProof.value differenceProof.type := by beta_type

include natLookup zeroLookup succLookup ltLookup addLookup eqLookup andLookup existsLookup in
theorem bounded_header : bounded.toVConstant.WF env := ⟨_, by beta_type⟩
include natLookup zeroLookup succLookup leLookup ltLookup addLookup eqLookup andLookup andIntroLookup
    andLeftLookup andRightLookup existsLookup existsIntroLookup existsElimLookup castLookup
    addOneLookup weakeningLookup successorBoundLookup differenceLookup in
theorem bounded_body : env.HasType bounded.uvars [] bounded.value bounded.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  let number := NatOrderProofs.number
  let Γ := [NatOrderProofs.lt (.bvar 1) (.bvar 0), number, number]
  let p := predicate (.bvar 2) (.bvar 1)
  let q := existsOf (.lam number (LeanSyntax.binary ``And
    (NatOrderProofs.lt (.bvar 0)
      (NatAddReduction.addition (.bvar 2) (NatOrderProofs.successor (.const ``Nat.zero []))))
    (EqualityRules.eqApp (.succ .zero) number (NatAddReduction.addition (.bvar 3) (.bvar 0)) (.bvar 2))))
  have hc : env.HasType 0 Γ (.const ``Exists.elim [.succ .zero])
      (LogicalEliminators.existsElim.type.instL [.succ .zero]) := by beta_type
  have hα := VEnv.HasType.app (a := number) hc (by beta_type)
  have hp := VEnv.HasType.app (a := p) hα (by beta_type)
  have hq := VEnv.HasType.app (a := q) hp (by beta_type)
  have he := VEnv.HasType.app
    (a := .app (.app (.app (.const differenceProof.name []) (.bvar 2)) (.bvar 1))
      (.app (.app (.app (.const weakening.name []) (.bvar 2)) (.bvar 1)) (.bvar 0)))
    hq (convert (by beta_type) (eta_predicate natLookup existsLookup (p := p) (by beta_type)))
  exact VEnv.HasType.app he (by beta_type)

/-- Admit `zeroBound` after checking its header and proof body. -/
def zeroObjects : List VObject := OpaqueAdmission.output ArithmeticAdditionOrder.objects zeroBound

theorem zero_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticAdditionOrder.objects)
    (.opaque zeroBound) (FiniteCertificates.environment zeroObjects) :=
  OpaqueAdmission.step _ _ (by apply zero_header <;> rfl)
    (by apply zero_body <;> rfl) rfl

/-- Admit `weakening` after checking its header and proof body. -/
def weakeningObjects : List VObject := OpaqueAdmission.output zeroObjects weakening

theorem weakening_step : SafeAdmission.Step (FiniteCertificates.environment zeroObjects)
    (.opaque weakening) (FiniteCertificates.environment weakeningObjects) :=
  OpaqueAdmission.step _ _ (by apply weakening_header <;> rfl)
    (by
      apply weakening_body (ordered := zero_step.ordered ArithmeticAdditionOrder.base_ordered) <;>
        first | rfl | decide) rfl

/-- Admit `successorBound` after checking its header and proof body. -/
def successorObjects : List VObject := OpaqueAdmission.output weakeningObjects successorBound

theorem successor_step : SafeAdmission.Step (FiniteCertificates.environment weakeningObjects)
    (.opaque successorBound) (FiniteCertificates.environment successorObjects) :=
  OpaqueAdmission.step _ _ (by apply successor_header <;> rfl)
    (by
      apply successor_body (ordered :=
        weakening_step.ordered (zero_step.ordered ArithmeticAdditionOrder.base_ordered)) <;>
        first | rfl | decide) rfl

/-- Admit the body-checked successor construction for differences. -/
def extensionObjects : List VObject := OpaqueAdmission.output successorObjects extension

theorem extension_step : SafeAdmission.Step (FiniteCertificates.environment successorObjects)
    (.opaque extension) (FiniteCertificates.environment extensionObjects) :=
  OpaqueAdmission.step _ _ (by apply extension_header <;> rfl)
    (by apply extension_body <;> rfl) rfl

/-- Admit `differenceProof` after checking its header and proof body. -/
def differenceObjects : List VObject := OpaqueAdmission.output extensionObjects differenceProof

theorem difference_step : SafeAdmission.Step (FiniteCertificates.environment extensionObjects)
    (.opaque differenceProof) (FiniteCertificates.environment differenceObjects) :=
  OpaqueAdmission.step _ _ (by apply difference_header <;> rfl)
    (by apply difference_body <;> rfl) rfl

/-- Admit `bounded` after checking its header and proof body. -/
def objects : List VObject := OpaqueAdmission.output differenceObjects bounded

theorem bounded_step : SafeAdmission.Step (FiniteCertificates.environment differenceObjects)
    (.opaque bounded) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (by apply bounded_header <;> rfl)
    (by apply bounded_body <;> rfl) rfl

/-- The bounded difference construction is an entirely body-checked extension. -/
theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticAdditionOrder.objects)
    [.opaque zeroBound, .opaque weakening, .opaque successorBound, .opaque extension,
      .opaque differenceProof, .opaque bounded]
    (FiniteCertificates.environment objects) :=
  .cons zero_step (.cons weakening_step (.cons successor_step
    (.cons extension_step (.cons difference_step (.cons bounded_step .nil)))))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticAdditionOrder.base_ordered

end VibeMath.Research.ArithmeticDifference
