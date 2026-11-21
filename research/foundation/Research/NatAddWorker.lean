import Research.NatAddMatcher
import Research.NatArithmeticHistory

/-! Check the native addition worker, including the history projection in its
successor branch. Every conversion uses the derived core computation rules. -/

open Lean4Lean

namespace VibeMath.Research.NatAddWorker

open NativeDeclarationData BetaTyping NatArithmeticHistory
open NatBelowDefinition (number below)
open NatRecursorReduction (successor)

/-- Core declaration data exported from `Nat.add._f`. Its header and body require separate admission
proofs. -/
def worker : VDefVal := nativeDefinition% Nat.add._f

/-- Newest-first worker context: the other operand, the recursion history, and the recursion index. -/
def context : List VExpr := [number, history (.bvar 0), number]
/-- The binary matcher motive returning a function from the selected index's history to a natural
number. -/
def matchMotive : VExpr := .lam number (.lam number (resultFunction (.bvar 0)))
/-- The core constant `Nat.zero` with no universe arguments. -/
def zero : VExpr := .const ``Nat.zero []
/-- The addition base branch returns the other operand and ignores the empty history. -/
def zeroBranch : VExpr := .lam number (.lam (history zero) (.bvar 1))
/-- Read the predecessor result from the history, apply it to the other operand, and take its
successor. -/
def succBranch : VExpr := .lam number (.lam number (.lam (history (successor (.bvar 0)))
  (successor (.app (projection (.bvar 1) (.bvar 0)) (.bvar 2)))))
/-- The type of the addition worker's zero branch, including its history argument. -/
def zeroBranchType : VExpr := .forallE number (resultFunction zero)
/-- The type of the successor branch, with the other operand and predecessor bound before the
history. -/
def succBranchType : VExpr := .forallE number (.forallE number (resultFunction (successor (.bvar 0))))

/-- The worker's inner matcher application in its index/history/operand context. -/
def computationBody (matcherName : Lean.Name) (z s : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.app (.const matcherName [one]) matchMotive)
    (.bvar 0)) (.bvar 2)) z) s) (.bvar 1)

/-- Construct a course-of-values worker using the named matcher and explicit zero/successor
branches. -/
def workerBody (matcherName : Lean.Name) (z s : VExpr) : VExpr :=
  .lam number (.lam (history (.bvar 0)) (.lam number (computationBody matcherName z s)))

-- Deliberately refer to the exact compiled helper in the pinned Lean version.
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
    (matcherLookup : env.constants ``Nat.add.match_1 = some NatAddMatcher.matcher.toVConstant)

include nat belowLookup in
theorem header : worker.toVConstant.WF env := by
  exact ⟨_, VEnv.HasType.forallE (number_type nat)
    (VEnv.HasType.forallE (history_type_one nat belowLookup (by type_tac)) (arrow_type nat))⟩

include nat belowLookup in
/-- The binary matcher motive is well typed in any context. -/
theorem match_type {Γ : List VExpr} :
    env.HasType 0 Γ matchMotive (.forallE number (.forallE number (.sort one))) :=
  VEnv.HasType.lam (number_type nat) (VEnv.HasType.lam (number_type nat)
    (result_type nat belowLookup (n := .bvar 0) (by type_tac)))

include nat belowLookup in
/-- Both motive applications reduce to the history-to-result function type. -/
theorem match_beta {Γ : List VExpr} {a b : VExpr}
    (ha : env.HasType 0 Γ a number) (hb : env.HasType 0 Γ b number) :
    env.IsDefEq 0 Γ (.app (.app matchMotive a) b) (resultFunction b) (.sort one) := by
  have hfirst : env.IsDefEq 0 Γ (.app matchMotive a) (.lam number (resultFunction (.bvar 0)))
      (.forallE number (.sort one)) :=
    VEnv.IsDefEq.beta (VEnv.HasType.lam (number_type nat) (result_type nat belowLookup (n := .bvar 0) (by type_tac))) ha
  have hsecond : env.IsDefEq 0 Γ (.app (.lam number (resultFunction (.bvar 0))) b)
      (resultFunction b) (.sort one) := by
    have h := VEnv.IsDefEq.beta (result_type nat belowLookup (Γ := number :: Γ) (n := .bvar 0) (by type_tac)) hb
    simpa [resultFunction, history, NatBelowInstances.application, motive, arrow, number, VExpr.inst] using h
  exact (VEnv.IsDefEq.appDF hfirst hb).trans hsecond

include nat zeroLookup belowLookup in
/-- The zero worker branch ignores its recursion history. -/
theorem zero_typed {Γ : List VExpr} : env.HasType 0 Γ zeroBranch zeroBranchType :=
  VEnv.HasType.lam (number_type nat)
    (VEnv.HasType.lam (history_type_one nat belowLookup (by type_tac)) (by type_tac))

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup in
/-- The successor worker branch reads and increments the preceding result. -/
theorem successor_body {Γ : List VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 0 (history (successor (.bvar 0)) :: number :: number :: Γ)
      (successor (.app (projection (.bvar 1) (.bvar 0)) (.bvar 2))) number := by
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
  have happ := VEnv.HasType.app hproj (show env.HasType 0
    (history (successor (.bvar 0)) :: number :: number :: Γ) (.bvar 2) number by type_tac)
  have hvalue := VEnv.HasType.app (VEnv.HasType.const succLookup (ls := []) (U := 0) (by decide) rfl) happ
  exact hvalue

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup in
/-- Abstract the three arguments of the checked successor computation. -/
theorem successor_typed {Γ : List VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 0 Γ succBranch succBranchType :=
  VEnv.HasType.lam (number_type nat) (VEnv.HasType.lam (number_type nat)
    (VEnv.HasType.lam (history_type_one nat belowLookup (by type_tac))
      (successor_body nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup
        ordered contextWF equation recEquation)))

include nat zeroLookup succLookup belowLookup in
/-- Assemble the common compiled worker from independently checked branches. -/
theorem assemble_body (matcherName : Lean.Name)
    (matcherLookup : env.constants matcherName = some NatAddMatcher.matcher.toVConstant)
    {z s : VExpr} (hzBranch : env.HasType 0 context z zeroBranchType)
    (hsBranch : env.HasType 0 context s succBranchType) :
    env.HasType 0 context (computationBody matcherName z s) number := by
  have hc : env.HasType 0 context (.const matcherName [one])
      (NatAddMatcher.matcher.type.instL [one]) := VEnv.HasType.const matcherLookup (by decide) rfl
  have hm := VEnv.HasType.app hc (match_type nat belowLookup)
  have ha := VEnv.HasType.app (a := .bvar 0) hm (by type_tac)
  have hb := VEnv.HasType.app (a := .bvar 2) ha (by type_tac)
  have hzeroEq : env.IsDefEq 0 context zeroBranchType
      (.forallE number (.app (.app matchMotive (.bvar 0)) zero)) (.sort (.imax one one)) :=
    VEnv.IsDefEq.forallEDF (number_type nat) (match_beta nat belowLookup (by type_tac) (by type_tac)).symm
  have hsuccEq : env.IsDefEq 0 context succBranchType
      (.forallE number (.forallE number (.app (.app matchMotive (.bvar 1)) (successor (.bvar 0)))))
      (.sort (.imax one (.imax one one))) :=
    VEnv.IsDefEq.forallEDF (number_type nat) (VEnv.IsDefEq.forallEDF (number_type nat)
      (match_beta nat belowLookup (by type_tac) (by type_tac)).symm)
  have hz := BetaTyping.convert hzBranch hzeroEq
  have hs := BetaTyping.convert hsBranch hsuccEq
  have hmatch := VEnv.HasType.app (VEnv.HasType.app hb hz) hs
  have hfunction := BetaTyping.convert hmatch (match_beta nat belowLookup (by type_tac) (by type_tac))
  have hfinal := VEnv.HasType.app hfunction
    (show env.HasType 0 context (.bvar 1) (history (.bvar 2)) by type_tac)
  exact hfinal

include nat zeroLookup succLookup belowLookup in
/-- Abstract the three binders around an independently checked worker computation. -/
theorem assemble (matcherName : Lean.Name)
    (matcherLookup : env.constants matcherName = some NatAddMatcher.matcher.toVConstant)
    {z s : VExpr} (hzBranch : env.HasType 0 context z zeroBranchType)
    (hsBranch : env.HasType 0 context s succBranchType) :
    env.HasType 0 [] (workerBody matcherName z s) worker.type :=
  VEnv.HasType.lam (number_type nat)
    (VEnv.HasType.lam (history_type_one nat belowLookup (by type_tac))
      (VEnv.HasType.lam (number_type nat)
        (assemble_body nat zeroLookup succLookup belowLookup matcherName matcherLookup hzBranch hsBranch)))

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup matcherLookup in
/-- The native worker computation before its three outer lambdas are introduced. -/
theorem computation_body (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 0 context (computationBody ``Nat.add.match_1 zeroBranch succBranch) number := by
  have hctx : OnCtx context (env.IsType 0) :=
    ⟨⟨⟨trivial, _, number_type nat⟩, _, history_type_one nat belowLookup (by type_tac)⟩, _, number_type nat⟩
  exact assemble_body nat zeroLookup succLookup belowLookup ``Nat.add.match_1 matcherLookup
    (zero_typed nat zeroLookup belowLookup)
    (successor_typed nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup
      ordered hctx equation recEquation)

include nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup matcherLookup in
theorem body (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType worker.uvars [] worker.value worker.type :=
  VEnv.HasType.lam (number_type nat)
    (VEnv.HasType.lam (history_type_one nat belowLookup (by type_tac))
      (VEnv.HasType.lam (number_type nat)
        (computation_body nat zeroLookup succLookup recLookup punit pprod fstLookup belowLookup
          matcherLookup ordered equation recEquation)))

/-- Extend `NatAddMatcher.objects` with the constant and defining equation of `worker`. -/
def objects : List VObject := DefinitionAdmission.output NatAddMatcher.objects worker

theorem step : SafeAdmission.Step (FiniteCertificates.environment NatAddMatcher.objects) (.def worker)
    (FiniteCertificates.environment objects) := by
  apply DefinitionAdmission.step _ _ (header rfl rfl) ?_ rfl
  apply body rfl rfl rfl rfl rfl rfl rfl rfl rfl NatAddMatcher.base_ordered <;>
    change VObject.defeq _ ∈ NatAddMatcher.objects <;>
    simp [NatAddMatcher.objects, NatBrecOnDefinition.objects, NatBrecOnGo.objects,
      ProductDefinitions.objects, ProductDefinitions.fstObjects, ProductDefinitions.casesObjects,
      DefinitionAdmission.output, NatBelowDefinition.objects, ProductAdmission.objects, ProductAdmission.unitObjects,
      NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, NatAdmission.objects]

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered NatAddMatcher.base_ordered

end VibeMath.Research.NatAddWorker
