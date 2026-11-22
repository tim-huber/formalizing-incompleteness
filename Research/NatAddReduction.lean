import Research.NatAddDefinition
import Research.NatAddWorkerReduction
import Research.NatArithmeticHistoryReduction

/-! Derive native addition at zero from its actual compiled wrapper and worker.
The course-of-values and matcher equations used here are proved computation
rules, not extra object-arithmetic axioms. -/

open Lean4Lean

namespace VibeMath.Research.NatAddReduction

open BetaTyping NatArithmeticHistory
open NatBelowDefinition (number)
open NatRecursorReduction (zero)

/-- The native binary addition application. -/
def addition (a b : VExpr) : VExpr := .app (.app (.const ``Nat.add []) a) b
/-- Its compiled course-of-values wrapper application. -/
def computation (a b : VExpr) : VExpr := .app
  (NatBrecOnInstances.brecCall one motive b (.const NatAddWorker.worker.name [])) a

variable {env : VEnv} (C : NatBrecOnInstances.Interface env)
    (matcherLookup : env.constants NatAddMatcher.matcher.name = some NatAddMatcher.matcher.toVConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)
    (brecLookup : env.constants ``Nat.brecOn = some NatBrecOnDefinition.brecOn.toVConstant)
    (workerLookup : env.constants NatAddWorker.worker.name = some NatAddWorker.worker.toVConstant)

include C brecLookup workerLookup in
private theorem unfold_open (definition : env.defeqs NatAddDefinition.addition.toDefEq) :
    env.IsDefEq 0 [number, number] (addition (.bvar 1) (.bvar 0))
      (computation (.bvar 1) (.bvar 0)) number := by
  have nat := C.nat
  have below := C.below
  have hδ : env.IsDefEq 0 [number, number] (.const ``Nat.add [])
      NatAddDefinition.addition.value NatAddDefinition.addition.type :=
    .extra definition (ls := []) (by simp) rfl
  have first := apply_lambda_right (a := .bvar 1) hδ (by beta_type) (by beta_type)
  exact apply_lambda_right (a := .bvar 0) first (by beta_type) (by beta_type)

include C brecLookup workerLookup in
theorem unfold_rule {Γ : List VExpr} {a b : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs NatAddDefinition.addition.toDefEq)
    (ha : env.HasType 0 Γ a number) (hb : env.HasType 0 Γ b number) :
    env.IsDefEq 0 Γ (addition a b) (computation a b) number := by
  have source := unfold_open C brecLookup workerLookup definition
  let args := (VExpr.Subst.id.cons a).cons b
  have typed : VEnv.Ctx.SubstEq env 0 Γ args args [number, number] :=
    .cons (.cons .nil (number_type C.nat) ha) (number_type C.nat) hb
  have out := source.subst C.ordered typed contextWF
  simpa [addition, computation, NatBrecOnInstances.brecCall, motive, arrow, number,
    args, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift] using out

include C matcherLookup casesLookup brecLookup workerLookup in
/-- Addition of zero is the first operand, by checked computation. -/
theorem zero_rule {Γ : List VExpr} {a : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs NatAddDefinition.addition.toDefEq)
    (workerEquation : env.defeqs NatAddWorker.worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (ha : env.HasType 0 Γ a number) : env.IsDefEq 0 Γ (addition a zero) a number := by
  have nat := C.nat
  have below := C.below
  have zeroLookup := C.zero
  have hz : env.HasType 0 Γ zero number := by beta_type
  have hf : env.HasType 0 Γ (.const NatAddWorker.worker.name [])
      (NatBrecOnInstances.functionType one motive) := by beta_type
  have recursion := NatBrecOnInstances.zero_rule C contextWF (by decide) (motive_type C.nat) hf
  have normalized := convert_eq recursion
    (VEnv.IsDefEq.beta (B := .sort one) (arrow_type C.nat) hz)
  have historyEq := NatBelowInstances.zero_rule C.nat C.zero C.succ C.recursor C.punit C.pprod
    C.ordered contextWF C.belowEquation C.zeroEquation (by decide) (motive_type C.nat)
  have empty : env.HasType 0 Γ (.const ``PUnit.unit [historyLevel]) (history zero) :=
    convert (VEnv.HasType.const C.unit (by decide) rfl) historyEq.symm
  exact (unfold_rule C brecLookup workerLookup contextWF definition ha hz).trans
    ((VEnv.IsDefEq.appDF normalized ha).trans
      (NatAddWorkerReduction.zero_rule C matcherLookup casesLookup contextWF workerEquation
        matcherEquation casesEquation empty ha))

include C matcherLookup casesLookup brecLookup workerLookup in
/-- Addition at a successor increments the previous addition result. -/
theorem succ_rule {Γ : List VExpr} {a n : VExpr}
    (contextWF : OnCtx Γ (env.IsType 0)) (definition : env.defeqs NatAddDefinition.addition.toDefEq)
    (workerEquation : env.defeqs NatAddWorker.worker.toDefEq)
    (matcherEquation : env.defeqs (NatMatcherReduction.equation NatAddMatcher.matcher.name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (ha : env.HasType 0 Γ a number) (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (addition a (NatRecursorReduction.successor n))
      (NatRecursorReduction.successor (addition a n)) number := by
  have nat := C.nat
  have below := C.below
  have hsn : env.HasType 0 Γ (NatRecursorReduction.successor n) number :=
    VEnv.HasType.app (VEnv.HasType.const C.succ (ls := []) (by decide) rfl) hn
  have hf : env.HasType 0 Γ (.const NatAddWorker.worker.name [])
      (NatBrecOnInstances.functionType one motive) := by beta_type
  have recursion := NatBrecOnInstances.succ_rule C contextWF (by decide) (motive_type C.nat) hn hf
  have normalized := convert_eq recursion
    (VEnv.IsDefEq.beta (B := .sort one) (arrow_type C.nat) hsn)
  have historyEq := NatBelowInstances.succ_rule C.nat C.zero C.succ C.recursor C.punit C.pprod
    C.ordered contextWF C.belowEquation C.succEquation (by decide) (motive_type C.nat) hn
  have helper := NatBrecOnInstances.go_typed C contextWF (by decide) (motive_type C.nat) hn hf
  have workerStep := NatAddWorkerReduction.succ_rule C matcherLookup casesLookup contextWF
    workerEquation matcherEquation casesEquation hn (convert helper historyEq.symm) ha
  have previous := NatArithmeticHistoryReduction.projection_go C contextWF hn hf
  have additionPrevious := unfold_rule C brecLookup workerLookup contextWF definition ha hn
  have readPrevious := (VEnv.IsDefEq.appDF previous ha).trans additionPrevious.symm
  have increment := VEnv.IsDefEq.appDF (VEnv.HasType.const C.succ (ls := []) (by decide) rfl) readPrevious
  exact (unfold_rule C brecLookup workerLookup contextWF definition ha hsn).trans
    ((VEnv.IsDefEq.appDF normalized ha).trans (workerStep.trans increment))

/-- The course-of-values interface persists through matcher, worker, and addition admission. -/
theorem base_interface :
    NatBrecOnInstances.Interface (FiniteCertificates.environment NatAddDefinition.objects) :=
  NatBrecOnInstances.base.mono
    (VEnv.LE.trans NatAddMatcher.step.monotone NatAddDefinition.history.monotone)
    NatAddDefinition.base_ordered

/-- The complete addition-zero equation in native syntax. -/
def zeroEquation : VDefEq := vdefeq((n : Nat) => Nat.add n Nat.zero ≡ n)

set_option maxRecDepth 6000 in
/-- The concrete admitted native addition definition satisfies its zero equation. -/
theorem base_zero : (FiniteCertificates.environment NatAddDefinition.objects).IsDefEq
    zeroEquation.uvars [] zeroEquation.lhs zeroEquation.rhs zeroEquation.type := by
  refine VEnv.IsDefEq.lamDF (number_type rfl) ?_
  exact zero_rule base_interface rfl rfl rfl rfl ⟨trivial, _, number_type rfl⟩
    (by decide) (by decide) (by decide) (by decide) (by beta_type)

/-- The complete native successor equation for addition. -/
def succEquation : VDefEq := vdefeq((a n : Nat) =>
  Nat.add a (Nat.succ n) ≡ Nat.succ (Nat.add a n))

set_option maxRecDepth 6000 in
/-- The concrete admitted native addition definition satisfies its successor equation. -/
theorem base_succ : (FiniteCertificates.environment NatAddDefinition.objects).IsDefEq
    succEquation.uvars [] succEquation.lhs succEquation.rhs succEquation.type := by
  refine VEnv.IsDefEq.lamDF (number_type rfl) (VEnv.IsDefEq.lamDF (number_type rfl) ?_)
  exact succ_rule base_interface rfl rfl rfl rfl
    ⟨⟨trivial, _, number_type rfl⟩, _, number_type rfl⟩
    (by decide) (by decide) (by decide) (by decide) (by beta_type) (by beta_type)

end VibeMath.Research.NatAddReduction
