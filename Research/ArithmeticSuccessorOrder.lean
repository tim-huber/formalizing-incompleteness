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

include nat succ leLookup reflLookup stepLookup inductionLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by
  beta_type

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
