import Research.NatBrecOnReduction
import Research.NatBelowInstances

/-! Universe-independent course-of-values computation. The interface contains
only concrete lookup, reduction-equation, and environment-ordering facts; the
constructed base supplies every field without an arithmetic hypothesis. -/

open Lean4Lean

namespace VibeMath.Research.NatBrecOnInstances

open BetaTyping
open NatBelowDefinition (number)
open NatBrecOnGo (context functionDomain)
open NatBelowReduction (motiveType)

/-- The admitted ingredients used to derive native course-of-values computation. -/
structure Interface (env : VEnv) : Prop where
  ordered : env.Ordered
  nat : env.constants ``Nat = some NatAdmission.natConstant
  zero : env.constants ``Nat.zero = some NatAdmission.zeroConstant
  succ : env.constants ``Nat.succ = some NatAdmission.succConstant
  recursor : env.constants ``Nat.rec = some NatAdmission.recConstant
  punit : env.constants ``PUnit = some ProductAdmission.punitConstant
  unit : env.constants ``PUnit.unit = some ProductAdmission.unitConstant
  pprod : env.constants ``PProd = some ProductAdmission.pprodConstant
  pair : env.constants ``PProd.mk = some ProductAdmission.mkConstant
  below : env.constants ``Nat.below = some NatBelowDefinition.below.toVConstant
  go : env.constants ``Nat.brecOn.go = some NatBrecOnGo.go.toVConstant
  fst : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant
  prodRec : env.constants ``PProd.rec = some ProductAdmission.prodRecConstant
  cases : env.constants ``PProd.casesOn = some ProductDefinitions.casesOn.toVConstant
  brecEquation : env.defeqs NatBrecOnDefinition.brecOn.toDefEq
  goEquation : env.defeqs NatBrecOnGo.go.toDefEq
  belowEquation : env.defeqs NatBelowDefinition.below.toDefEq
  zeroEquation : env.defeqs NatAdmission.zeroEquation
  succEquation : env.defeqs NatAdmission.succEquation
  fstEquation : env.defeqs ProductDefinitions.fst.toDefEq
  casesEquation : env.defeqs ProductDefinitions.casesOn.toDefEq
  prodEquation : env.defeqs ProductAdmission.prodEquation

/-- Every interface field is established in the concrete admitted base. -/
theorem base : Interface (FiniteCertificates.environment NatBrecOnDefinition.objects) where
  ordered := NatBrecOnDefinition.base_ordered
  nat := rfl
  zero := rfl
  succ := rfl
  recursor := rfl
  punit := rfl
  unit := rfl
  pprod := rfl
  pair := rfl
  below := rfl
  go := rfl
  fst := rfl
  prodRec := rfl
  cases := rfl
  brecEquation := by decide
  goEquation := by decide
  belowEquation := by decide
  zeroEquation := by decide
  succEquation := by decide
  fstEquation := by decide
  casesEquation := by decide
  prodEquation := by decide

/-- The course-of-values function type at an explicit result universe. -/
def functionType (u : VLevel) (m : VExpr) : VExpr := .forallE number
  (.forallE (NatBelowInstances.application u m.lift (.bvar 0))
    (.app (m.liftN 2) (.bvar 1)))
/-- Apply the public recursor at an explicit universe. -/
def brecCall (u : VLevel) (m n f : VExpr) : VExpr :=
  .app (.app (.app (.const ``Nat.brecOn [u]) m) n) f
/-- Apply the native helper that builds the previous result/history pair. -/
def goCall (u : VLevel) (m n f : VExpr) : VExpr :=
  .app (.app (.app (.const ``Nat.brecOn.go [u]) m) n) f

variable {env : VEnv} (C : Interface env)

include C

/-- Checked environment extensions preserve the recursor interface. -/
theorem Interface.mono {env' : VEnv} (extension : env ≤ env') (ordered : env'.Ordered) :
    Interface env' where
  ordered := ordered
  nat := extension.constants C.nat
  zero := extension.constants C.zero
  succ := extension.constants C.succ
  recursor := extension.constants C.recursor
  punit := extension.constants C.punit
  unit := extension.constants C.unit
  pprod := extension.constants C.pprod
  pair := extension.constants C.pair
  below := extension.constants C.below
  go := extension.constants C.go
  fst := extension.constants C.fst
  prodRec := extension.constants C.prodRec
  cases := extension.constants C.cases
  brecEquation := extension.defeqs C.brecEquation
  goEquation := extension.defeqs C.goEquation
  belowEquation := extension.defeqs C.belowEquation
  zeroEquation := extension.defeqs C.zeroEquation
  succEquation := extension.defeqs C.succEquation
  fstEquation := extension.defeqs C.fstEquation
  casesEquation := extension.defeqs C.casesEquation
  prodEquation := extension.defeqs C.prodEquation

private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u : VLevel} {m n f : VExpr}
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) (hf : env.HasType U Γ f (functionType u m)) :
    VEnv.Ctx.SubstEq env U Γ (NatBrecOnReduction.arguments m n f)
      (NatBrecOnReduction.arguments m n f) (context.map (VExpr.instL [u])) := by
  have nat := C.nat
  have below := C.below
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have hM : env.HasType 1 [] motiveType (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    by beta_type
  have hF : env.HasType 1 [number, motiveType] functionDomain
      (.sort (.imax (.succ .zero) (.imax NatBelowDefinition.level (.param 0)))) := by beta_type
  refine .cons (.cons (.cons .nil (hM.instL levels) hm)
    (VEnv.HasType.const C.nat (by simp) rfl) hn) (hF.instL levels) ?_
  simpa [VEnv.HasType, functionDomain, NatBrecOnGo.functionType, functionType,
    NatBelowReduction.application, NatBelowInstances.application, number,
    NatBrecOnReduction.arguments, VExpr.instL, VLevel.inst, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift,
    VExpr.liftN, liftVar, VExpr.liftN_liftN] using hf

private theorem context_wf : OnCtx context (env.IsType 1) := by
  have nat := C.nat
  have below := C.below
  exact ⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩

/-- The helper returns a current value paired with its preceding history. -/
theorem go_typed {U : Nat} {Γ : List VExpr} {u : VLevel} {m n f : VExpr}
    (contextWF : OnCtx Γ (env.IsType U)) (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) (hf : env.HasType U Γ f (functionType u m)) :
    env.HasType U Γ (goCall u m n f)
      (ProductProjectionTyping.product u (NatBelowInstances.level u)
        (.app m n) (NatBelowInstances.application u m n)) := by
  have go := C.go
  have source : env.HasType 1 context
      (NatBrecOnReduction.goCall (.bvar 2) (.bvar 1) (.bvar 0))
      (NatBrecOnGo.resultType (.bvar 2) (.bvar 1)) := by beta_type
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have out := (source.instL levels).subst C.ordered (arguments_typed C hu hm hn hf) contextWF
  simpa [goCall, NatBrecOnReduction.goCall, NatBrecOnGo.resultType,
    ProductProjectionTyping.product, NatBelowReduction.product, NatBelowDefinition.level,
    NatBelowInstances.level, NatBelowReduction.application, NatBelowInstances.application,
    NatBrecOnReduction.arguments, VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

/-- At any universe, the public recursor projects the current result from its helper. -/
theorem unfold_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m n f : VExpr}
    (contextWF : OnCtx Γ (env.IsType U)) (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) (hf : env.HasType U Γ f (functionType u m)) :
    env.IsDefEq U Γ (brecCall u m n f)
      (ProductProjectionTyping.firstCall u (NatBelowInstances.level u)
        (.app m n) (NatBelowInstances.application u m n) (goCall u m n f)) (.app m n) := by
  have source := NatBrecOnReduction.brec_unfold_rule C.nat C.below C.go C.fst C.ordered
    (context_wf C) C.brecEquation
    (show env.HasType 1 context (.bvar 2) motiveType by beta_type)
    (show env.HasType 1 context (.bvar 1) number by beta_type)
    (show env.HasType 1 context (.bvar 0) (NatBrecOnGo.functionType (.bvar 2)) by beta_type)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have out := (source.instL levels).subst C.ordered (arguments_typed C hu hm hn hf) contextWF
  simpa [brecCall, goCall, NatBrecOnReduction.brecCall, NatBrecOnReduction.goCall,
    NatBrecOnReduction.projection, ProductProjectionTyping.firstCall, NatBelowDefinition.level,
    NatBelowInstances.level, NatBelowReduction.application, NatBelowInstances.application,
    NatBrecOnReduction.arguments, VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

/-- At any universe, the zero computation uses the empty recursion history. -/
theorem zero_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m f : VExpr}
    (contextWF : OnCtx Γ (env.IsType U)) (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hf : env.HasType U Γ f (functionType u m)) :
    env.IsDefEq U Γ (brecCall u m NatRecursorReduction.zero f)
      (.app (.app f NatRecursorReduction.zero) (.const ``PUnit.unit [NatBelowInstances.level u]))
      (.app m NatRecursorReduction.zero) := by
  have source := NatBrecOnReduction.zero_rule C.nat C.zero C.succ C.recursor C.punit C.unit
    C.pprod C.pair C.below C.go C.fst C.prodRec C.cases C.ordered (context_wf C)
    C.brecEquation C.goEquation C.belowEquation C.zeroEquation C.succEquation
    C.fstEquation C.casesEquation C.prodEquation
    (show env.HasType 1 context (.bvar 2) motiveType by beta_type)
    (show env.HasType 1 context (.bvar 0) (NatBrecOnGo.functionType (.bvar 2)) by beta_type)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args := arguments_typed C hu hm
    (show env.HasType U Γ NatRecursorReduction.zero number from
      VEnv.HasType.const C.zero (by simp) rfl) hf
  have out := (source.instL levels).subst C.ordered args contextWF
  simpa [brecCall, NatBrecOnReduction.brecCall, NatBrecOnGo.unit, NatBelowDefinition.level,
    NatBelowInstances.level, NatBelowReduction.zero, NatRecursorReduction.zero,
    NatBrecOnReduction.arguments, VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

/-- At any universe, the successor computation receives the previous result/history pair. -/
theorem succ_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m n f : VExpr}
    (contextWF : OnCtx Γ (env.IsType U)) (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) (hf : env.HasType U Γ f (functionType u m)) :
    env.IsDefEq U Γ (brecCall u m (NatRecursorReduction.successor n) f)
      (.app (.app f (NatRecursorReduction.successor n)) (goCall u m n f))
      (.app m (NatRecursorReduction.successor n)) := by
  have source := NatBrecOnReduction.succ_rule C.nat C.zero C.succ C.recursor C.punit C.unit
    C.pprod C.pair C.below C.go C.fst C.prodRec C.cases C.ordered (context_wf C)
    C.brecEquation C.goEquation C.belowEquation C.zeroEquation C.succEquation
    C.fstEquation C.casesEquation C.prodEquation
    (show env.HasType 1 context (.bvar 2) motiveType by beta_type)
    (show env.HasType 1 context (.bvar 1) number by beta_type)
    (show env.HasType 1 context (.bvar 0) (NatBrecOnGo.functionType (.bvar 2)) by beta_type)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have out := (source.instL levels).subst C.ordered (arguments_typed C hu hm hn hf) contextWF
  simpa [brecCall, goCall, NatBrecOnReduction.brecCall, NatBrecOnReduction.goCall,
    NatRecursorReduction.successor, NatBrecOnReduction.arguments, VExpr.instL,
    VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

end VibeMath.Research.NatBrecOnInstances
