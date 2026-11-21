import Research.NatMulMatcher

/-! Check the native multiplication worker. Reuse the checked matcher assembly;
its zero branch returns zero and its successor branch adds the new factor to
the preceding result using the already admitted native Nat.add. -/

open Lean4Lean

namespace VibeMath.Research.NatMulWorker

open NativeDeclarationData BetaTyping NatArithmeticHistory
open NatBelowDefinition (number below)
open NatRecursorReduction (successor)

/-- Core declaration data exported from `Nat.mul._f`. Its header and body require separate admission
proofs. -/
def worker : VDefVal := nativeDefinition% Nat.mul._f

/-- The core constant `Nat.zero` with no universe arguments. -/
def zero : VExpr := .const ``Nat.zero []
/-- The multiplication base branch returns zero and ignores the other operand and empty history. -/
def zeroBranch : VExpr := .lam number (.lam (history zero) zero)
/-- Read the predecessor product from the history, apply it to the other operand, and add that
operand once more. -/
def succBranch : VExpr := .lam number (.lam number (.lam (history (successor (.bvar 0)))
  (.app (.app (.const ``Nat.add []) (.app (projection (.bvar 1) (.bvar 0)) (.bvar 2))) (.bvar 2))))

theorem same_type : worker.type = NatAddWorker.worker.type := rfl

-- The exact auxiliary name belongs to the pinned native implementation.
set_option linter.auxLemma false
variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (punit : env.constants ``PUnit = some ProductAdmission.punitConstant)
    (pprod : env.constants ``PProd = some ProductAdmission.pprodConstant)
    (fstLookup : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant)
    (belowLookup : env.constants ``Nat.below = some below.toVConstant)
    (matcherLookup : env.constants ``Nat.mul.match_1 = some NatMulMatcher.matcher.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)

include nat belowLookup in
theorem header : worker.toVConstant.WF env := NatAddWorker.header nat belowLookup

include nat zeroLookup belowLookup in
/-- The zero multiplication branch returns the checked zero constructor. -/
theorem zero_typed {Γ : List VExpr} :
    env.HasType 0 Γ zeroBranch NatAddWorker.zeroBranchType :=
  VEnv.HasType.lam (number_type nat)
    (VEnv.HasType.lam (history_type_one nat belowLookup (by type_tac)) (by type_tac))

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup addLookup in
/-- The successor branch reads the preceding product and adds the other operand. -/
theorem successor_body {Γ : List VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 0 (history (successor (.bvar 0)) :: number :: number :: Γ)
      (.app (.app (.const ``Nat.add []) (.app (projection (.bvar 1) (.bvar 0)) (.bvar 2)))
        (.bvar 2)) number := by
  have hctx : OnCtx (number :: number :: Γ) (env.IsType 0) :=
    ⟨⟨contextWF, _, number_type nat⟩, _, number_type nat⟩
  have hs : env.HasType 0 (number :: number :: Γ) (successor (.bvar 0)) number := by type_tac
  have hhistory := history_type_one nat belowLookup hs
  have hproj := projection_typed nat zeroLookup succLookup recLookup punit pprod fstLookup
    (Γ := history (successor (.bvar 0)) :: number :: number :: Γ)
    ordered ⟨hctx, _, hhistory⟩ equation recEquation
    (show env.HasType 0 (history (successor (.bvar 0)) :: number :: number :: Γ) (.bvar 1) number by type_tac)
    (show env.HasType 0 (history (successor (.bvar 0)) :: number :: number :: Γ)
      (.bvar 0) (history (successor (.bvar 1))) by type_tac)
  have ha : env.HasType 0 (history (successor (.bvar 0)) :: number :: number :: Γ) (.bvar 2) number := by type_tac
  have previous := VEnv.HasType.app hproj ha
  have hvalue := VEnv.HasType.app
    (VEnv.HasType.app (VEnv.HasType.const addLookup (ls := []) (U := 0) (by decide) rfl) previous) ha
  exact hvalue

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup addLookup in
/-- Abstract the operand, predecessor, and recursion history around the checked branch body. -/
theorem successor_typed {Γ : List VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 0 Γ succBranch NatAddWorker.succBranchType :=
  VEnv.HasType.lam (number_type nat) (VEnv.HasType.lam (number_type nat)
    (VEnv.HasType.lam (history_type_one nat belowLookup (by type_tac))
      (successor_body nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup addLookup
        ordered contextWF equation recEquation)))

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup matcherLookup addLookup in
theorem body (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType worker.uvars [] worker.value worker.type := by
  have hctx : OnCtx NatAddWorker.context (env.IsType 0) :=
    ⟨⟨⟨trivial, _, number_type nat⟩, _, history_type_one nat belowLookup (by type_tac)⟩, _, number_type nat⟩
  exact NatAddWorker.assemble nat zeroLookup succLookup belowLookup ``Nat.mul.match_1 matcherLookup
    (zero_typed nat zeroLookup belowLookup)
    (successor_typed nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup addLookup
      ordered hctx equation recEquation)

/-- Extend `NatMulMatcher.objects` with the constant and defining equation of `worker`. -/
def objects : List VObject := DefinitionAdmission.output NatMulMatcher.objects worker

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatMulMatcher.objects) (.def worker)
    (FiniteCertificates.environment objects) := by
  apply DefinitionAdmission.step _ _ (header rfl rfl) ?_ rfl
  apply body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl NatMulMatcher.base_ordered <;>
    change VObject.defeq _ ∈ NatMulMatcher.objects <;>
    simp [NatMulMatcher.objects, NatAddDefinition.objects, NatAddWorker.objects,
      NatAddMatcher.objects, NatBrecOnDefinition.objects, NatBrecOnGo.objects,
      ProductDefinitions.objects, ProductDefinitions.fstObjects, ProductDefinitions.casesObjects,
      DefinitionAdmission.output, NatBelowDefinition.objects, ProductAdmission.objects, ProductAdmission.unitObjects,
      NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, NatAdmission.objects]

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatMulMatcher.base_ordered

end VibeMath.Research.NatMulWorker
