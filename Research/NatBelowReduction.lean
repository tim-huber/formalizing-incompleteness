import Research.NatBelowDefinition
import Research.NatRecursorReduction

/-!
Typed unfolding and computation for native Nat.below. These equalities are
proved from its admitted body and the Nat recursor equations.
-/

open Lean4Lean

namespace VibeMath.Research.NatBelowReduction

open NatBelowDefinition BetaTyping

/-- The natural-number-indexed family in the ambient universe parameter. -/
def motiveType : VExpr := .forallE number (.sort (.param 0))
/-- The core constant `Nat.zero` with no universe arguments. -/
def zero : VExpr := .const ``Nat.zero []
/-- The empty history type, instantiated at the history universe. -/
def unitType : VExpr := .const ``PUnit [level]
/-- The history-type successor branch pairing the current motive value with the preceding history. -/
def branch (m : VExpr) : VExpr := .lam number (.lam (.sort level)
  (.app (.app (.const ``PProd [.param 0, level]) (.app (m.liftN 2) (.bvar 1))) (.bvar 0)))
/-- The primitive-recursive history type at index `n`, before folding it back into `Nat.below`. -/
def computation (m n : VExpr) : VExpr :=
  NatRecursorReduction.recursorAt (.succ level) motive unitType (branch m) n
/-- The corresponding `Nat.below` call at the ambient universe parameter. -/
def application (m n : VExpr) : VExpr := .app (.app (.const ``Nat.below [.param 0]) m) n

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (punit : env.constants ``PUnit = some punitConstant)
    (pprod : env.constants ``PProd = some pprodConstant)

include nat zeroLookup succLookup recLookup punit pprod in
theorem unfold_rule {Γ : List VExpr} {m n : VExpr}
    (ordered : env.Ordered) (equation : env.defeqs below.toDefEq)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number) :
    env.IsDefEq 1 Γ (application m n) (computation m n) (.sort level) := by
  have hδ : env.IsDefEq 1 Γ (.const ``Nat.below [.param 0])
      (.lam motiveType innerValue) (.forallE motiveType (.forallE number (.sort level))) :=
    .extra equation (ls := [.param 0]) (by decide) rfl
  have hi : env.HasType 1 (motiveType :: Γ) innerValue (.forallE number (.sort level)) :=
    (inner_body nat zeroLookup succLookup recLookup punit pprod).weakR ordered (by repeat constructor) Γ
  have hr : env.HasType 1 (number :: motiveType :: Γ) recursionValue (.sort level) :=
    (recursion_body nat zeroLookup succLookup recLookup punit pprod).weakR ordered (by repeat constructor) Γ
  have hrm : env.HasType 1 (number :: Γ) (recursionValue.inst m 1) (.sort level) :=
    hr.instN ordered (.succ .zero) hm
  have firstBeta := VEnv.IsDefEq.beta hi hm
  have secondBeta := VEnv.IsDefEq.beta hrm hn
  have out := (VEnv.IsDefEq.appDF ((VEnv.IsDefEq.appDF hδ hm).trans firstBeta) hn).trans secondBeta
  simpa [application, computation, NatRecursorReduction.recursorAt, recursionValue, innerValue,
    stepValue, branch, motive, number, unitType, VExpr.inst, VExpr.instVar,
    VExpr.inst_liftN_lo] using out

include nat zeroLookup succLookup pprod in
theorem branch_typed {Γ : List VExpr} {m : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 1))
    (hm : env.HasType 1 Γ m motiveType) :
    env.HasType 1 Γ (branch m) rawStep := by
  let σ := (VExpr.Subst.id.cons m).cons zero
  have args : VEnv.Ctx.SubstEq env 1 Γ σ σ context :=
    .cons (.cons .nil (by type_tac) hm) (by type_tac) (by type_tac)
  have h := (step_body nat succLookup pprod).subst ordered args contextWF
  simpa [σ, motiveType, branch, stepValue, rawStep, motive, number, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN, VExpr.liftN, liftVar] using h

include nat zeroLookup succLookup recLookup punit pprod in
theorem zero_rule {Γ : List VExpr} {m : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 1))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.zeroEquation)
    (hm : env.HasType 1 Γ m motiveType) :
    env.IsDefEq 1 Γ (application m zero) unitType (.sort level) := by
  have hz : env.HasType 1 Γ zero number := by type_tac
  have hmotive : env.HasType 1 Γ motive (.forallE number (.sort (.succ level))) := by type_tac
  have hβ : env.IsDefEq 1 Γ (.app motive zero) (.sort level) (.sort (.succ level)) :=
    .beta (VEnv.HasType.sort (by decide)) hz
  have hu : env.HasType 1 Γ unitType (.app motive zero) :=
    .defeqDF hβ.symm (by type_tac)
  have hs := branch_typed nat zeroLookup succLookup pprod ordered contextWF hm
  have hrec := NatRecursorReduction.zero_rule nat zeroLookup succLookup recLookup
    ordered contextWF recEquation (by decide) hmotive hu hs
  exact (unfold_rule nat zeroLookup succLookup recLookup punit pprod ordered equation hm hz).trans
    (BetaTyping.convert_eq hrec hβ)

/-- Form the product used to extend a history by one motive result. -/
def product (a b : VExpr) : VExpr := .app (.app (.const ``PProd [.param 0, level]) a) b

/-- The product beneath the history branch's index and preceding-history binders. -/
def branchBody (m : VExpr) : VExpr := product (.app (m.liftN 2) (.bvar 1)) (.bvar 0)

private theorem product_level {Γ : List VExpr} :
    env.IsDefEq 1 Γ (.sort (.max (.max (.succ .zero) (.param 0)) level)) (.sort level)
      (.sort (.succ (.max (.max (.succ .zero) (.param 0)) level))) :=
  .sortDF (by decide) (by decide) (by unfold level; core_level)

include pprod in
theorem product_typed {Γ : List VExpr} {a b : VExpr}
    (ha : env.HasType 1 Γ a (.sort (.param 0))) (hb : env.HasType 1 Γ b (.sort level)) :
    env.HasType 1 Γ (product a b) (.sort level) := by
  have hc : env.HasType 1 Γ (.const ``PProd [.param 0, level])
      (pprodConstant.type.instL [.param 0, level]) := VEnv.HasType.const pprod (by decide) rfl
  exact BetaTyping.convert (VEnv.HasType.app (VEnv.HasType.app hc ha) hb) product_level

include pprod in
theorem product_congr_right {Γ : List VExpr} {a b b' : VExpr}
    (ha : env.HasType 1 Γ a (.sort (.param 0)))
    (hb : env.IsDefEq 1 Γ b b' (.sort level)) :
    env.IsDefEq 1 Γ (product a b) (product a b') (.sort level) := by
  have hc : env.HasType 1 Γ (.const ``PProd [.param 0, level])
      (pprodConstant.type.instL [.param 0, level]) := VEnv.HasType.const pprod (by decide) rfl
  exact BetaTyping.convert_eq (VEnv.IsDefEq.appDF (VEnv.HasType.app hc ha) hb) product_level

include pprod in
private theorem branchBody_typed {Γ : List VExpr} {m : VExpr}
    (ordered : env.Ordered) (hm : env.HasType 1 Γ m motiveType) :
    env.HasType 1 (.sort level :: number :: Γ) (branchBody m) (.sort level) := by
  have hm' : env.HasType 1 (.sort level :: number :: Γ) (m.liftN 2) motiveType :=
    hm.weakN ordered (.zero [.sort level, number])
  exact product_typed pprod (VEnv.HasType.app hm' (by type_tac)) (by type_tac)

include pprod in
private theorem branch_beta {Γ : List VExpr} {m n h : VExpr}
    (ordered : env.Ordered) (hm : env.HasType 1 Γ m motiveType)
    (hn : env.HasType 1 Γ n number) (hh : env.HasType 1 Γ h (.sort level)) :
    env.IsDefEq 1 Γ (.app (.app (branch m) n) h) (product (.app m n) h) (.sort level) := by
  have hb := branchBody_typed pprod ordered hm
  have hb' : env.HasType 1 (.sort level :: Γ) ((branchBody m).inst n 1) (.sort level) :=
    hb.instN ordered (.succ .zero) hn
  have firstBeta : env.IsDefEq 1 Γ (.app (branch m) n)
      (.lam (.sort level) ((branchBody m).inst n 1)) (.forallE (.sort level) (.sort level)) :=
    .beta (VEnv.HasType.lam (VEnv.HasType.sort (by decide)) hb) hn
  have out := (VEnv.IsDefEq.appDF firstBeta hh).trans (VEnv.IsDefEq.beta hb' hh)
  simpa [branchBody, product, number, VExpr.inst, VExpr.instVar, VExpr.inst_liftN_lo] using out

include nat zeroLookup succLookup recLookup punit pprod in
theorem succ_rule {Γ : List VExpr} {m n : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 1))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number) :
    env.IsDefEq 1 Γ (application m (NatRecursorReduction.successor n))
      (product (.app m n) (application m n)) (.sort level) := by
  have hz : env.HasType 1 Γ zero number := by type_tac
  have hsucc : env.HasType 1 Γ (NatRecursorReduction.successor n) number :=
    VEnv.HasType.app (VEnv.HasType.const succLookup (by decide) rfl) hn
  have hmotive : env.HasType 1 Γ motive (.forallE number (.sort (.succ level))) := by type_tac
  have hzβ : env.IsDefEq 1 Γ (.app motive zero) (.sort level) (.sort (.succ level)) :=
    .beta (VEnv.HasType.sort (by decide)) hz
  have hsβ : env.IsDefEq 1 Γ (.app motive (NatRecursorReduction.successor n))
      (.sort level) (.sort (.succ level)) := .beta (VEnv.HasType.sort (by decide)) hsucc
  have hu : env.HasType 1 Γ unitType (.app motive zero) := .defeqDF hzβ.symm (by type_tac)
  have hs := branch_typed nat zeroLookup succLookup pprod ordered contextWF hm
  have hrec := NatRecursorReduction.succ_rule nat zeroLookup succLookup recLookup
    ordered contextWF recEquation (by decide) hmotive hu hs hn
  have unfoldN := unfold_rule nat zeroLookup succLookup recLookup punit pprod ordered equation hm hn
  have betaRule := branch_beta pprod ordered hm hn unfoldN.hasType.2
  have productRule := product_congr_right pprod (VEnv.HasType.app hm hn) unfoldN.symm
  exact (unfold_rule nat zeroLookup succLookup recLookup punit pprod ordered equation hm hsucc).trans
    ((BetaTyping.convert_eq hrec hsβ).trans (betaRule.trans productRule))

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def zeroEquation : VDefEq :=
  vdefeq((m : Nat → Sort u) => @Nat.below m Nat.zero ≡ PUnit.{max 1 u})

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def succEquation : VDefEq :=
  vdefeq((m : Nat → Sort u) (n : Nat) =>
    @Nat.below m (Nat.succ n) ≡ PProd (m n) (@Nat.below m n))

private theorem below_present :
    (FiniteCertificates.environment objects).defeqs below.toDefEq := by
  change VObject.defeq below.toDefEq ∈ objects
  simp [objects, DefinitionAdmission.output]

private theorem zero_present :
    (FiniteCertificates.environment objects).defeqs NatAdmission.zeroEquation := by
  change VObject.defeq NatAdmission.zeroEquation ∈ objects
  simp [objects, DefinitionAdmission.output, ProductAdmission.objects, ProductAdmission.unitObjects,
    NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, NatAdmission.objects]

private theorem succ_present :
    (FiniteCertificates.environment objects).defeqs NatAdmission.succEquation := by
  change VObject.defeq NatAdmission.succEquation ∈ objects
  simp [objects, DefinitionAdmission.output, ProductAdmission.objects, ProductAdmission.unitObjects,
    NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, NatAdmission.objects]

/-- A closed, derived computation equation in the actual constructed environment. -/
theorem base_zero : (FiniteCertificates.environment objects).IsDefEq zeroEquation.uvars []
    zeroEquation.lhs zeroEquation.rhs zeroEquation.type := by
  have nat : (FiniteCertificates.environment objects).constants ``Nat = some NatAdmission.natConstant := rfl
  refine VEnv.IsDefEq.lamDF (by type_tac) ?_
  exact zero_rule rfl rfl rfl rfl rfl rfl base_ordered
    ⟨trivial, _, by type_tac⟩ below_present zero_present (by type_tac)

/-- The successor history consists of the current value paired with the earlier history. -/
theorem base_succ : (FiniteCertificates.environment objects).IsDefEq succEquation.uvars []
    succEquation.lhs succEquation.rhs succEquation.type := by
  have nat : (FiniteCertificates.environment objects).constants ``Nat = some NatAdmission.natConstant := rfl
  refine VEnv.IsDefEq.lamDF (by type_tac) (VEnv.IsDefEq.lamDF (by type_tac) ?_)
  exact succ_rule rfl rfl rfl rfl rfl rfl base_ordered
    ⟨⟨trivial, _, by type_tac⟩, _, by type_tac⟩ below_present succ_present (by type_tac) (by type_tac)

end VibeMath.Research.NatBelowReduction
