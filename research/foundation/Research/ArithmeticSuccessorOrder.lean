import Research.ArithmeticTransitivity
import Research.NatLeInduction

/-! Successor preserves the native inductive order. The proof uses a checked
endpoint-induction wrapper, admitted with its body, and no object arithmetic axiom. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticSuccessorOrder

open NativeDeclarationData NatOrderProofs BetaTyping

set_option maxRecDepth 8000

/-- Successor monotonicity derived directly by order induction. -/
theorem succ_le_succ (n m : Nat) (h : Nat.le n m) : Nat.le (Nat.succ n) (Nat.succ m) :=
  NatLeInduction.induction n (fun k => Nat.le (Nat.succ n) (Nat.succ k))
    (@Nat.le.refl (Nat.succ n))
    (fun k _ ih => @Nat.le.step (Nat.succ n) (Nat.succ k) ih) m h

/-- The native theorem is syntax data until its header and body are checked below. -/
def declaration : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticSuccessorOrder.succ_le_succ

/-- Newest-first context: order evidence, upper bound, lower bound. -/
def context : List VExpr := [le (.bvar 1) (.bvar 0), number, number]
/-- The endpoint predicate asserting monotonicity of successor. -/
def motive : VExpr := .lam number (le (successor (.bvar 3)) (successor (.bvar 0)))
/-- The induction step extends the successor inequality by one constructor. -/
def stepValue : VExpr := .lam number (.lam (le (.bvar 3) (.bvar 0))
  (.lam (le (successor (.bvar 4)) (successor (.bvar 1)))
    (.app (.app (.app (.const ``Nat.le.step []) (successor (.bvar 5)))
      (successor (.bvar 2))) (.bvar 0))))
/-- The minor-premise type before reducing the endpoint predicate. -/
def stepType : VExpr := .forallE number (.forallE (le (.bvar 3) (.bvar 0))
  (.forallE (.app motive.lift.lift (.bvar 1))
    (.app (motive.liftN 3) (successor (.bvar 2)))))

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (reflLookup : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (stepLookup : env.constants ``Nat.le.step = some NatLeAdmission.stepConstant)
    (inductionLookup : env.constants NatLeInduction.declaration.name =
      some NatLeInduction.declaration.toVConstant)

include nat succ leLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup stepLookup in
private theorem step_typed : env.HasType 0 context stepValue stepType := by
  have raw : env.HasType 0 context stepValue
      (.forallE number (.forallE (le (.bvar 3) (.bvar 0))
        (.forallE (le (successor (.bvar 4)) (successor (.bvar 1)))
          (le (successor (.bvar 5)) (successor (successor (.bvar 2))))))) := by beta_type
  refine convert (u := .zero) raw ?_
  refine forall_prop_eq (u := .succ .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) ?_ ?_
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  · refine VEnv.IsDefEq.symm ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

include nat succ leLookup reflLookup stepLookup inductionLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 context (.const NatLeInduction.declaration.name [])
      (NatLeInduction.declaration.type.instL []) := by beta_type
  have hn := VEnv.HasType.app (a := .bvar 2) hc (by beta_type)
  have hp := VEnv.HasType.app (a := motive) hn (by beta_type)
  have hz := VEnv.HasType.app (a := .app (.const ``Nat.le.refl []) (successor (.bvar 2))) hp
    (by beta_type)
  have hs := VEnv.HasType.app hz (step_typed nat succ leLookup stepLookup)
  have hm := VEnv.HasType.app (a := .bvar 1) hs (by beta_type)
  have hh := VEnv.HasType.app (a := .bvar 0) hm (by beta_type)
  exact convert hh (VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type))

/-- Admit the reusable induction wrapper after the existing arithmetic proofs. -/
def inductionObjects : List VObject :=
  OpaqueAdmission.output ArithmeticTransitivity.objects NatLeInduction.declaration
/-- Admit the successor monotonicity theorem after checking its proof body. -/
def objects : List VObject := OpaqueAdmission.output inductionObjects declaration

theorem induction_step : SafeAdmission.Step
    (FiniteCertificates.environment ArithmeticTransitivity.objects)
    (.opaque NatLeInduction.declaration) (FiniteCertificates.environment inductionObjects) :=
  OpaqueAdmission.step _ _ (NatLeInduction.header rfl rfl rfl)
    (NatLeInduction.body rfl rfl rfl rfl rfl rfl ArithmeticTransitivity.base_ordered) rfl

theorem successor_step : SafeAdmission.Step (FiniteCertificates.environment inductionObjects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl) (body rfl rfl rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticTransitivity.objects)
    [.opaque NatLeInduction.declaration, .opaque declaration] (FiniteCertificates.environment objects) :=
  .cons induction_step (.cons successor_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticTransitivity.base_ordered

end VibeMath.Research.ArithmeticSuccessorOrder
