import Research.ClassicalBase

/-! Further arithmetic base witnesses in the formal core environment.
The positivity of successors is derived by induction from Nat.le constructors;
zeroLe is then a checked recursor proof of Foundation's exact translated axiom. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticOrderBase

open NativeDeclarationData LogicalAdmission NatOrderProofs BetaTyping

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem zero_lt_succ (n : Nat) : Nat.lt Nat.zero (Nat.succ n) :=
  @Nat.rec (fun n => Nat.le (Nat.succ Nat.zero) (Nat.succ n))
    (@Nat.le.refl (Nat.succ Nat.zero))
    (fun n h => @Nat.le.step (Nat.succ Nat.zero) (Nat.succ n) h) n

theorem zero_le (n : Nat) : Eq Nat.zero n ∨ Nat.lt Nat.zero n :=
  @Nat.rec (fun n => Eq Nat.zero n ∨ Nat.lt Nat.zero n)
    (Or.inl (@Eq.refl Nat Nat.zero))
    (fun n _ => Or.inr (zero_lt_succ n)) n

def positivity : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticOrderBase.zero_lt_succ
def zeroLeProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticOrderBase.zero_le

def positivityBody : VExpr := match positivity.value with | .lam _ b => b | _ => .sort .zero

theorem zeroLe_type : zeroLeProof.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe := rfl

def zero : VExpr := .const ``Nat.zero []
def one : VExpr := successor zero
def positivityMotive : VExpr := .lam number (le one (successor (.bvar 0)))
def positivityStep : VExpr := .lam number (.lam (le one (successor (.bvar 0)))
  (.app (.app (.app (.const ``Nat.le.step []) one) (successor (.bvar 1))) (.bvar 0)))
def condition (n : VExpr) : VExpr := LeanSyntax.binary ``Or
  (EqualityRules.eqApp (.succ .zero) number zero n) (lt zero n)
def zeroLeMotive : VExpr := .lam number (condition (.bvar 0))
def zeroLeStep : VExpr := .lam number (.lam (condition (.bvar 0))
  (.app (.app (.app (.const ``Or.inr [])
    (EqualityRules.eqApp (.succ .zero) number zero (successor (.bvar 1))))
    (lt zero (successor (.bvar 1)))) (.app (.const positivity.name []) (.bvar 1))))

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (reflLeLookup : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (stepLeLookup : env.constants ``Nat.le.step = some NatLeAdmission.stepConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (positivityLookup : env.constants positivity.name = some positivity.toVConstant)

include natLookup zeroLookup succLookup ltLookup in
theorem positivity_header : positivity.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup leLookup stepLeLookup in
theorem positivity_step_typed {Γ : List VExpr} : env.HasType 0 Γ positivityStep
    (NatRecursorReduction.stepType positivityMotive) := by
  have raw : env.HasType 0 Γ positivityStep
      (.forallE number (.forallE (le one (successor (.bvar 0)))
        (le one (successor (successor (.bvar 1)))))) := by beta_type
  refine convert (u := .zero) raw ?_
  refine forall_prop_eq (u := .succ .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) ?_ ?_
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

include natLookup zeroLookup succLookup recLookup leLookup reflLeLookup stepLeLookup in
theorem positivity_body (ordered : env.Ordered) (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType positivity.uvars [] positivity.value positivity.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 [number] (.const ``Nat.rec [.zero])
      (NatAdmission.recConstant.type.instL [.zero]) := by beta_type
  have hm := VEnv.HasType.app (a := positivityMotive) hc (by beta_type)
  have hz := VEnv.HasType.app (a := .app (.const ``Nat.le.refl []) one) hm (by beta_type)
  have hs := VEnv.HasType.app hz (positivity_step_typed natLookup zeroLookup succLookup leLookup stepLeLookup)
  have hn := VEnv.HasType.app (a := .bvar 0) hs (by beta_type)
  have raw : env.HasType 0 [number] positivityBody
      (le (successor (.const ``Nat.zero [])) (successor (.bvar 0))) :=
    convert hn (VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type))
  exact convert raw (unfold_lt natLookup succLookup leLookup ordered equation
    (by beta_type) (by beta_type)).symm

include natLookup zeroLookup eqLookup orLookup ltLookup in
theorem zeroLe_header : zeroLeProof.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup eqLookup orLookup inrLookup ltLookup positivityLookup in
theorem zeroLe_step_typed {Γ : List VExpr} : env.HasType 0 Γ zeroLeStep
    (NatRecursorReduction.stepType zeroLeMotive) := by
  have raw : env.HasType 0 Γ zeroLeStep
      (.forallE number (.forallE (condition (.bvar 0)) (condition (successor (.bvar 1))))) := by beta_type
  refine convert (u := .zero) raw ?_
  refine forall_prop_eq (u := .succ .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) ?_ ?_
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

include natLookup zeroLookup succLookup recLookup eqLookup reflLookup orLookup inlLookup inrLookup
  ltLookup positivityLookup in
theorem zeroLe_body : env.HasType zeroLeProof.uvars [] zeroLeProof.value zeroLeProof.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 [number] (.const ``Nat.rec [.zero])
      (NatAdmission.recConstant.type.instL [.zero]) := by beta_type
  have hm := VEnv.HasType.app (a := zeroLeMotive) hc (by beta_type)
  have hz := VEnv.HasType.app (a := .app (.app (.app (.const ``Or.inl [])
      (EqualityRules.eqApp (.succ .zero) number zero zero)) (lt zero zero))
        (.app (.app (.const ``Eq.refl [.succ .zero]) number) zero)) hm (by beta_type)
  have hs := VEnv.HasType.app hz
    (zeroLe_step_typed natLookup zeroLookup succLookup ltLookup eqLookup orLookup inrLookup positivityLookup)
  exact convert (VEnv.HasType.app (a := .bvar 0) hs (by beta_type))
    (VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type))

def positivityObjects : List VObject := OpaqueAdmission.output ClassicalBase.objects positivity
def objects : List VObject := OpaqueAdmission.output positivityObjects zeroLeProof

theorem positivity_step : SafeAdmission.Step (FiniteCertificates.environment ClassicalBase.objects)
    (.opaque positivity) (FiniteCertificates.environment positivityObjects) :=
  OpaqueAdmission.step _ _ (positivity_header rfl rfl rfl rfl)
    (positivity_body rfl rfl rfl rfl rfl rfl rfl ClassicalBase.base_ordered (by decide)) rfl

theorem zeroLe_step : SafeAdmission.Step (FiniteCertificates.environment positivityObjects)
    (.opaque zeroLeProof) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (zeroLe_header rfl rfl rfl rfl rfl)
    (zeroLe_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ClassicalBase.objects)
    [.opaque positivity, .opaque zeroLeProof] (FiniteCertificates.environment objects) :=
  .cons positivity_step (.cons zeroLe_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ClassicalBase.base_ordered

theorem zeroLe : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) := by
  refine ⟨.const zeroLeProof.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const zeroLeProof.name [])
      (zeroLeProof.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← zeroLe_type]
  simpa [zeroLeProof, VExpr.instL, VLevel.inst] using hc

theorem zeroLe_of_extension {env : VEnv}
    (extension : FiniteCertificates.environment objects ≤ env) :
    LeanTarget.Provable env (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) := by
  obtain ⟨proof, checked⟩ := zeroLe
  exact ⟨proof, VEnv.HasType.mono extension checked⟩

theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) := by
  obtain ⟨proof, checked⟩ := ClassicalBase.zeroLtOne
  exact ⟨proof, VEnv.HasType.mono history.monotone checked⟩

end VibeMath.Research.ArithmeticOrderBase
