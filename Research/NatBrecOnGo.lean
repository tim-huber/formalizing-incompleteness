import Research.NatBelowReduction
import Research.ProductDefinitions

/-! Check the native course-of-values recursion helper against the core rules.
The Nat.below conversions used here are derived computation theorems. -/

open Lean4Lean

namespace VibeMath.Research.NatBrecOnGo

open NativeDeclarationData BetaTyping
open NatBelowDefinition (number level below)
open NatBelowReduction (motiveType zero unitType application product)
open NatRecursorReduction (successor)

/-- Core declaration data exported from `Nat.brecOn.go`. Its header and body require separate
admission proofs. -/
def go : VDefVal := nativeDefinition% Nat.brecOn.go

/-- Pair the current motive result with the complete history of earlier results. -/
def resultType (m n : VExpr) : VExpr := product (.app m n) (application m n)
/-- The primitive-recursion motive producing a result/history pair at each natural-number index. -/
def recMotive (m : VExpr) : VExpr := .lam number (resultType m.lift (.bvar 0))
/-- The course-of-values step type: from an index and its history, produce the motive at that index. -/
def functionType (m : VExpr) : VExpr := .forallE number
  (.forallE (application m.lift (.bvar 0)) (.app (m.liftN 2) (.bvar 1)))
/-- The unique inhabitant of the empty history type. -/
def unit : VExpr := .const ``PUnit.unit [level]
/-- Construct a result/history pair with the explicit result and history types. -/
def pair (A B a b : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``PProd.mk [.param 0, level]) A) B) a) b

/-- At zero, call the course-of-values function on the empty history and retain that history in the
pair. -/
def zeroValue (m f : VExpr) : VExpr :=
  pair (.app m zero) unitType (.app (.app f zero) unit) unit

/-- At a successor, compute the new result from the previous pair and retain that pair as the new
history. -/
def stepBody (m f n ih : VExpr) : VExpr :=
  pair (.app m (successor n)) (resultType m n) (.app (.app f (successor n)) ih) ih

/-- The course-of-values function's type in the motive/index context. -/
def functionDomain : VExpr := functionType (.bvar 1)
/-- Newest-first context containing the course-of-values function, index, and motive. -/
def context : List VExpr := [functionDomain, number, motiveType]
/-- The normalized primitive-recursion step type on result/history pairs. -/
def normalStep : VExpr := .forallE number
  (.forallE (resultType (.bvar 3) (.bvar 0)) (resultType (.bvar 4) (successor (.bvar 1))))
/-- Extract the body below the three binders of the exported `go` declaration; later shape checks
exclude the fallback. -/
def computationBody : VExpr := match go.value with
  | .lam _ (.lam _ (.lam _ b)) => b
  | _ => .sort .zero

/-- Abstract the predecessor and its result/history pair from the successor-step construction. -/
def stepValue : VExpr := .lam number
  (.lam (resultType (.bvar 3) (.bvar 0)) (stepBody (.bvar 4) (.bvar 2) (.bvar 1) (.bvar 0)))

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (punit : env.constants ``PUnit = some ProductAdmission.punitConstant)
    (unitLookup : env.constants ``PUnit.unit = some ProductAdmission.unitConstant)
    (pprod : env.constants ``PProd = some ProductAdmission.pprodConstant)
    (mkLookup : env.constants ``PProd.mk = some ProductAdmission.mkConstant)
    (belowLookup : env.constants ``Nat.below = some below.toVConstant)

include nat pprod belowLookup in
theorem header : go.toVConstant.WF env := ⟨_, by type_tac⟩

include belowLookup in
private theorem below_typed {Γ : List VExpr} {m n : VExpr}
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number) :
    env.HasType 1 Γ (application m n) (.sort level) :=
  VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.const belowLookup (by decide) rfl) hm) hn

include pprod belowLookup in
private theorem result_typed {Γ : List VExpr} {m n : VExpr}
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number) :
    env.HasType 1 Γ (resultType m n) (.sort level) :=
  NatBelowReduction.product_typed pprod (VEnv.HasType.app hm hn) (below_typed belowLookup hm hn)

include pprod belowLookup in
theorem motive_body {Γ : List VExpr} {m : VExpr}
    (ordered : env.Ordered) (hm : env.HasType 1 Γ m motiveType) :
    env.HasType 1 (number :: Γ) (resultType m.lift (.bvar 0)) (.sort level) :=
  result_typed pprod belowLookup (hm.weak ordered) (by type_tac)

include pprod belowLookup in
theorem motive_beta {Γ : List VExpr} {m n : VExpr}
    (ordered : env.Ordered) (hm : env.HasType 1 Γ m motiveType)
    (hn : env.HasType 1 Γ n number) :
    env.IsDefEq 1 Γ (.app (recMotive m) n) (resultType m n) (.sort level) := by
  have h := VEnv.IsDefEq.beta (motive_body pprod belowLookup ordered hm) hn
  simpa [recMotive, resultType, product, application, VExpr.inst, VExpr.inst_lift] using h

include mkLookup in
private theorem pair_typed {Γ : List VExpr} {A B a b : VExpr}
    (hA : env.HasType 1 Γ A (.sort (.param 0))) (hB : env.HasType 1 Γ B (.sort level))
    (ha : env.HasType 1 Γ a A) (hb : env.HasType 1 Γ b B) :
    env.HasType 1 Γ (pair A B a b) (product A B) := by
  have hc : env.HasType 1 Γ (.const ``PProd.mk [.param 0, level])
      (ProductAdmission.mkConstant.type.instL [.param 0, level]) :=
    VEnv.HasType.const mkLookup (by decide) rfl
  have hab : env.HasType 1 Γ (.app (.app (.const ``PProd.mk [.param 0, level]) A) B)
      (.forallE A (.forallE B.lift (product (A.liftN 2) (B.liftN 2)))) := by
    simpa [ProductAdmission.mkConstant, product, VExpr.instL, VLevel.inst, VExpr.inst,
      VExpr.instVar, VExpr.inst_liftN_lo, VExpr.lift] using VEnv.HasType.app (VEnv.HasType.app hc hA) hB
  have ha' : env.HasType 1 Γ (.app (.app (.app (.const ``PProd.mk [.param 0, level]) A) B) a)
      (.forallE B (product A.lift B.lift)) := by
    simpa [product, VExpr.inst, VExpr.inst_liftN_lo, VExpr.inst_lift, VExpr.lift] using VEnv.HasType.app hab ha
  simpa [pair, product, VExpr.inst, VExpr.inst_lift] using VEnv.HasType.app ha' hb

/-- Apply the recursion function to an index, retaining its history argument. -/
theorem function_apply {Γ : List VExpr} {m f n : VExpr}
    (hf : env.HasType 1 Γ f (functionType m)) (hn : env.HasType 1 Γ n number) :
    env.HasType 1 Γ (.app f n) (.forallE (application m n) (VExpr.app m n).lift) := by
  have h := VEnv.HasType.app hf hn
  simpa [functionType, application, number, VExpr.inst, VExpr.inst_lift,
    VExpr.inst_liftN_lo, VExpr.lift, VExpr.liftN] using h

/-- Apply the recursion function to a well-typed index and its history. -/
theorem function_eval {Γ : List VExpr} {m f n h : VExpr}
    (hf : env.HasType 1 Γ f (functionType m)) (hn : env.HasType 1 Γ n number)
    (hh : env.HasType 1 Γ h (application m n)) :
    env.HasType 1 Γ (.app (.app f n) h) (.app m n) := by
  simpa only [VExpr.inst_lift] using VEnv.HasType.app (function_apply hf hn) hh

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup in
theorem zero_typed {Γ : List VExpr} {m f : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 1))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.zeroEquation)
    (hm : env.HasType 1 Γ m motiveType) (hf : env.HasType 1 Γ f (functionType m)) :
    env.HasType 1 Γ (zeroValue m f) (resultType m zero) := by
  have hz : env.HasType 1 Γ zero number := by type_tac
  have hunit : env.HasType 1 Γ unit unitType := by type_tac
  have hzero := NatBelowReduction.zero_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF equation recEquation hm
  have hv := function_eval hf hz (BetaTyping.convert hunit hzero.symm)
  have hp := pair_typed mkLookup (VEnv.HasType.app hm hz) (by type_tac) hv hunit
  exact BetaTyping.convert hp (NatBelowReduction.product_congr_right pprod (VEnv.HasType.app hm hz) hzero.symm)

include nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup in
theorem step_typed {Γ : List VExpr} {m f n ih : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 1))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hf : env.HasType 1 Γ f (functionType m))
    (hn : env.HasType 1 Γ n number) (hih : env.HasType 1 Γ ih (resultType m n)) :
    env.HasType 1 Γ (stepBody m f n ih) (resultType m (successor n)) := by
  have hsn : env.HasType 1 Γ (successor n) number :=
    VEnv.HasType.app (VEnv.HasType.const succLookup (by decide) rfl) hn
  have hsucc := NatBelowReduction.succ_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF equation recEquation hm hn
  have hv := function_eval hf hsn (BetaTyping.convert hih hsucc.symm)
  have hp := pair_typed mkLookup (VEnv.HasType.app hm hsn) (result_typed pprod belowLookup hm hn) hv hih
  exact BetaTyping.convert hp (NatBelowReduction.product_congr_right pprod (VEnv.HasType.app hm hsn) hsucc.symm)

include nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup in
/-- The checked primitive-recursion step, including the motive beta conversions. -/
theorem rec_step_typed (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (succEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 1 context stepValue (NatRecursorReduction.stepType (recMotive (.bvar 2))) := by
  have hctx : OnCtx context (env.IsType 1) :=
    ⟨⟨⟨trivial, _, by type_tac⟩, _, by type_tac⟩, _, by type_tac⟩
  have hs : env.HasType 1 context stepValue normalStep := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact step_typed nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup
      ordered ⟨⟨hctx, _, by type_tac⟩, _, by type_tac⟩ equation succEquation
      (by type_tac) (by type_tac) (by type_tac) (by type_tac)
  have hstepEq : env.IsDefEq 1 context normalStep (NatRecursorReduction.stepType (recMotive (.bvar 2)))
      (.sort (.imax (.succ .zero) (.imax level level))) := by
    refine VEnv.IsDefEq.forallEDF (by type_tac) ?_
    refine VEnv.IsDefEq.forallEDF (motive_beta pprod belowLookup ordered (by type_tac) (by type_tac)).symm ?_
    exact (motive_beta pprod belowLookup ordered (by type_tac) (by type_tac)).symm
  exact BetaTyping.convert hs hstepEq

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup in
theorem computation_body (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation) (succEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType 1 context computationBody (resultType (.bvar 2) (.bvar 1)) := by
  have hm : env.HasType 1 context (.bvar 2) motiveType := by type_tac
  have hf : env.HasType 1 context (.bvar 0) (functionType (.bvar 2)) := by type_tac
  have ht : env.HasType 1 context (.bvar 1) number := by type_tac
  have hctx : OnCtx context (env.IsType 1) :=
    ⟨⟨⟨trivial, _, by type_tac⟩, _, by type_tac⟩, _, by type_tac⟩
  have hmot : env.HasType 1 context (recMotive (.bvar 2)) (.forallE number (.sort level)) :=
    VEnv.HasType.lam (by type_tac) (motive_body pprod belowLookup ordered hm)
  have hz := zero_typed nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup
    ordered hctx equation zeroEquation hm hf
  have hz' := BetaTyping.convert hz (motive_beta pprod belowLookup ordered hm (by type_tac)).symm
  have hs' := rec_step_typed nat zeroLookup succLookup recLookup punit pprod mkLookup belowLookup
    ordered equation succEquation
  have hrec := VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app
    (VEnv.HasType.app (VEnv.HasType.const recLookup (ls := [level]) (by decide) rfl) hmot) hz') hs') ht
  have hfinal := BetaTyping.convert hrec (motive_beta pprod belowLookup ordered hm ht)
  exact hfinal

include nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup in
theorem body (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (zeroEquation : env.defeqs NatAdmission.zeroEquation) (succEquation : env.defeqs NatAdmission.succEquation) :
    env.HasType go.uvars [] go.value go.type :=
  VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (computation_body nat zeroLookup succLookup recLookup punit unitLookup pprod mkLookup belowLookup
      ordered equation zeroEquation succEquation)))

/-- Extend `ProductDefinitions.objects` with the constant and defining equation of `go`. -/
def objects : List VObject := DefinitionAdmission.output ProductDefinitions.objects go

theorem step : SafeAdmission.Step (FiniteCertificates.environment ProductDefinitions.objects) (.def go)
    (FiniteCertificates.environment objects) := by
  apply DefinitionAdmission.step _ _ (header rfl rfl rfl) ?_ rfl
  apply body rfl rfl rfl rfl rfl rfl rfl rfl rfl ProductDefinitions.base_ordered <;>
    change VObject.defeq _ ∈ ProductDefinitions.objects <;>
    simp [ProductDefinitions.objects, ProductDefinitions.fstObjects, ProductDefinitions.casesObjects,
      DefinitionAdmission.output, NatBelowDefinition.objects, ProductAdmission.objects, ProductAdmission.unitObjects,
      NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, NatAdmission.objects]

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ProductDefinitions.base_ordered

end VibeMath.Research.NatBrecOnGo
