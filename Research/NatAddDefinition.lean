import Research.NatAddWorker

/-! Check and admit the final native Nat.add definition. This uses the actual
compiled recursive worker and course-of-values recursion implementation. -/

open Lean4Lean

namespace VibeMath.Research.NatAddDefinition

open NativeDeclarationData BetaTyping NatArithmeticHistory
open NatBelowDefinition (number below)

/-- Core declaration data exported from `Nat.add`. Its header and body require separate admission
proofs. -/
def addition : VDefVal := nativeDefinition% Nat.add

/-- The two natural-number operands, stored newest binder first for the addition wrapper. -/
def context : List VExpr := [number, number]
/-- The dependent worker type: a recursion index, its stored history, and the motive's result at
that index. -/
def rawWorkerType : VExpr := .forallE number
  (.forallE (history (.bvar 0)) (.app motive (.bvar 1)))

/-- Build the two-argument addition wrapper from `Nat.brecOn` and the named worker, recursing on the
second operand. -/
def wrapperBody (workerName : Lean.Name) : VExpr :=
  .lam number (.lam number (.app
    (.app (.app (.app (.const ``Nat.brecOn [one]) motive) (.bvar 0)) (.const workerName [])) (.bvar 1)))

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (belowLookup : env.constants ``Nat.below = some below.toVConstant)
    (brecLookup : env.constants ``Nat.brecOn = some NatBrecOnDefinition.brecOn.toVConstant)
    (workerLookup : env.constants ``Nat.add._f = some NatAddWorker.worker.toVConstant)

include nat in
theorem header : addition.toVConstant.WF env := ⟨_, by type_tac⟩

include nat belowLookup brecLookup in
theorem wrapper_typed (workerName : Lean.Name)
    (workerLookup : env.constants workerName = some NatAddWorker.worker.toVConstant) :
    env.HasType 0 [] (wrapperBody workerName) addition.type := by
  have hb : env.HasType 0 context (.const ``Nat.brecOn [one])
      (NatBrecOnDefinition.brecOn.type.instL [one]) := VEnv.HasType.const brecLookup (by decide) rfl
  have hm := VEnv.HasType.app hb (motive_type nat)
  have hn := VEnv.HasType.app (a := .bvar 0) hm (by type_tac)
  have hw : env.HasType 0 context (.const workerName []) NatAddWorker.worker.type :=
    VEnv.HasType.const workerLookup (by decide) rfl
  have hwEq : env.IsDefEq 0 context NatAddWorker.worker.type rawWorkerType
      (.sort (.imax one (.imax historyLevel one))) := by
    refine VEnv.IsDefEq.forallEDF (number_type nat) ?_
    refine VEnv.IsDefEq.forallEDF (history_type nat belowLookup (by type_tac)) ?_
    exact (VEnv.IsDefEq.beta (arrow_type nat) (show env.HasType 0
      (history (.bvar 0) :: number :: context) (.bvar 1) number by type_tac)).symm
  have hw' := BetaTyping.convert hw hwEq
  have hrec := VEnv.HasType.app hn hw'
  have hβ : env.IsDefEq 0 context (.app motive (.bvar 0)) arrow (.sort one) :=
    VEnv.IsDefEq.beta (arrow_type nat) (by type_tac)
  have hf := BetaTyping.convert hrec hβ
  have hfinal := VEnv.HasType.app hf (show env.HasType 0 context (.bvar 1) number by type_tac)
  exact VEnv.HasType.lam (number_type nat) (VEnv.HasType.lam (number_type nat) hfinal)

include nat belowLookup brecLookup workerLookup in
theorem body : env.HasType addition.uvars [] addition.value addition.type :=
  wrapper_typed nat belowLookup brecLookup ``Nat.add._f workerLookup

/-- Extend `NatAddWorker.objects` with the constant and defining equation of `addition`. -/
def objects : List VObject := DefinitionAdmission.output NatAddWorker.objects addition

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatAddWorker.objects) (.def addition)
    (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (header rfl) (body rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment NatAddMatcher.objects)
    [.def NatAddWorker.worker, .def addition] (FiniteCertificates.environment objects) :=
  .cons NatAddWorker.step (.cons step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatAddWorker.base_ordered

theorem addition_lookup : (FiniteCertificates.environment objects).constants ``Nat.add =
    some ⟨0, LeanTyping.binaryNat⟩ := rfl

end VibeMath.Research.NatAddDefinition
