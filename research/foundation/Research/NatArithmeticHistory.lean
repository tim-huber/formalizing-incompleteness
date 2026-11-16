import Research.NatBelowInstances
import Research.ProductProjectionTyping

/-! Specialize recursive histories to the native arithmetic motive Nat → Nat,
including explicit universe conversions and the successor-history projection. -/

open Lean4Lean

namespace VibeMath.Research.NatArithmeticHistory

open BetaTyping
open NatBelowDefinition (number below)
open NatRecursorReduction (successor)

/-- Universe level one, the successor of the proposition universe. -/
def one : VLevel := .succ .zero
/-- The universe level of `Nat.below` for the natural-function motive. -/
def historyLevel : VLevel := NatBelowInstances.level one
/-- The core function type `Nat → Nat` stored at each arithmetic recursion stage. -/
def arrow : VExpr := .forallE number number
/-- The constant natural-function motive used by the addition and multiplication histories. -/
def motive : VExpr := .lam number arrow
/-- Apply `Nat.below` to the arithmetic motive at the specified recursion index. -/
def history (n : VExpr) : VExpr := NatBelowInstances.application one motive n
/-- Pair the newest natural-function result with the preceding history. -/
def pairType (n : VExpr) : VExpr := ProductProjectionTyping.product one one arrow (history n)
/-- Expand the arithmetic history into its primitive `Nat.rec` implementation, with unit base and
product step. -/
def expandedHistory (n : VExpr) : VExpr :=
  NatRecursorReduction.recursorAt (.succ one) (.lam number (.sort one)) (.const ``PUnit [one])
    (.lam number (.lam (.sort one)
      (.app (.app (.const ``PProd [one, one]) (.app motive (.bvar 1))) (.bvar 0)))) n

/-- Project the newest stored function from a successor history using the expanded history type. -/
def projection (n h : VExpr) : VExpr :=
  ProductProjectionTyping.firstCall one one (.app motive n) (expandedHistory n) h

/-- The worker result type taking the index's history to a natural number. -/
def resultFunction (n : VExpr) : VExpr := .forallE (history n) number

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (punit : env.constants ``PUnit = some ProductAdmission.punitConstant)
    (pprod : env.constants ``PProd = some ProductAdmission.pprodConstant)
    (fstLookup : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant)
    (belowLookup : env.constants ``Nat.below = some below.toVConstant)

include nat in
theorem number_type {Γ : List VExpr} : env.HasType 0 Γ number (.sort one) :=
  VEnv.HasType.const nat (by decide) rfl

private theorem at_one {Γ : List VExpr} {e : VExpr} {l : VLevel}
    (ht : env.HasType 0 Γ e (.sort l)) (hl : l.WF 0) (he : l ≈ one) :
    env.HasType 0 Γ e (.sort one) :=
  .defeqDF (.sortDF hl (by decide) he) ht

include nat in
theorem arrow_type {Γ : List VExpr} : env.HasType 0 Γ arrow (.sort one) :=
  at_one (VEnv.HasType.forallE (number_type nat) (number_type nat)) (by decide) (by rfl)

include nat in
theorem motive_type {Γ : List VExpr} : env.HasType 0 Γ motive (.forallE number (.sort one)) :=
  VEnv.HasType.lam (number_type nat) (arrow_type nat)

include nat belowLookup in
theorem history_type {Γ : List VExpr} {n : VExpr} (hn : env.HasType 0 Γ n number) :
    env.HasType 0 Γ (history n) (.sort historyLevel) :=
  VEnv.HasType.app (VEnv.HasType.app
    (VEnv.HasType.const belowLookup (ls := [one]) (U := 0) (by decide) rfl) (motive_type nat)) hn

include nat belowLookup in
theorem history_type_one {Γ : List VExpr} {n : VExpr} (hn : env.HasType 0 Γ n number) :
    env.HasType 0 Γ (history n) (.sort one) :=
  at_one (history_type nat belowLookup hn) (by decide) (by rfl)

include nat belowLookup in
theorem result_type {Γ : List VExpr} {n : VExpr} (hn : env.HasType 0 Γ n number) :
    env.HasType 0 Γ (resultFunction n) (.sort one) :=
  at_one (VEnv.HasType.forallE (history_type_one nat belowLookup hn) (number_type nat))
    (by decide) (by rfl)

include nat zeroLookup succLookup recLookup punit pprod belowLookup in
theorem successor_history {Γ : List VExpr} {n : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation)
    (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (history (successor n)) (pairType n) (.sort historyLevel) := by
  have hrec := NatBelowInstances.succ_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF equation recEquation (by decide) (motive_type nat) hn
  have hmβ : env.IsDefEq 0 Γ (.app motive n) arrow (.sort one) :=
    VEnv.IsDefEq.beta (arrow_type nat) hn
  have hc : env.IsDefEq 0 Γ (.const ``PProd [one, historyLevel]) (.const ``PProd [one, one])
      (ProductAdmission.pprodConstant.type.instL [one, historyLevel]) :=
    .constDF pprod (by decide) (by decide) rfl
      (.cons rfl (.cons (by rfl) .nil))
  have hp := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hc hmβ) (history_type nat belowLookup hn)
  have he : env.IsDefEq 0 Γ (.sort (.max (.max (.succ .zero) one) historyLevel)) (.sort historyLevel)
      (.sort (.succ (.max (.max (.succ .zero) one) historyLevel))) :=
    .sortDF (by decide) (by decide) (by rfl)
  exact hrec.trans (BetaTyping.convert_eq hp he)

include nat zeroLookup succLookup recLookup punit pprod in
theorem unfold_history {Γ : List VExpr} {n : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (hn : env.HasType 0 Γ n number) :
    env.IsDefEq 0 Γ (history n) (expandedHistory n) (.sort historyLevel) := by
  have h := NatBelowInstances.unfold_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF equation (by decide) (motive_type nat) hn
  have hnLevels : VEnv.EqUpToLevels 0 n n :=
    (VEnv.EqUpToLevels.refl (VEnv.CtxStrong.strong ordered contextWF).levelWF (hn.strong ordered contextWF)).1
  apply h.eqUpToLevels ordered contextWF
  unfold NatBelowInstances.computation NatBelowInstances.product NatRecursorReduction.recursorAt
    expandedHistory NatBelowInstances.level motive arrow number
  repeat' first
    | assumption
    | exact VEnv.EqUpToLevels.bvar
    | apply VEnv.EqUpToLevels.app
    | apply VEnv.EqUpToLevels.lam
    | apply VEnv.EqUpToLevels.forallE
    | exact VEnv.EqUpToLevels.sort (by decide) (by decide) rfl
    | exact VEnv.EqUpToLevels.const (by decide) (by decide) (by repeat' constructor)

include nat zeroLookup succLookup recLookup punit pprod fstLookup in
theorem projection_typed {Γ : List VExpr} {n h : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType 0))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation)
    (hn : env.HasType 0 Γ n number) (hh : env.HasType 0 Γ h (history (successor n))) :
    env.HasType 0 Γ (projection n h) arrow := by
  have hrec := NatBelowInstances.succ_rule nat zeroLookup succLookup recLookup punit pprod
    ordered contextWF equation recEquation (by decide) (motive_type nat) hn
  have hunfold := unfold_history nat zeroLookup succLookup recLookup punit pprod ordered contextWF equation hn
  have hA := VEnv.HasType.app (motive_type nat) hn
  have hB := at_one hunfold.hasType.2 (by decide) (by rfl)
  have hc : env.IsDefEq 0 Γ (.const ``PProd [one, historyLevel]) (.const ``PProd [one, one])
      (ProductAdmission.pprodConstant.type.instL [one, historyLevel]) :=
    .constDF pprod (by decide) (by decide) rfl (.cons rfl (.cons rfl .nil))
  have hp := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hc hA) hunfold
  have he : env.IsDefEq 0 Γ (.sort (.max (.max (.succ .zero) one) historyLevel)) (.sort historyLevel)
      (.sort (.succ (.max (.max (.succ .zero) one) historyLevel))) := .sortDF (by decide) (by decide) rfl
  have converted := BetaTyping.convert hh (hrec.trans (BetaTyping.convert_eq hp he))
  have hprojection := ProductProjectionTyping.first_constant_typed fstLookup (by decide) (by decide) hA hB converted
  have hmβ : env.IsDefEq 0 Γ (.app motive n) arrow (.sort one) := VEnv.IsDefEq.beta (arrow_type nat) hn
  exact BetaTyping.convert hprojection hmβ

end VibeMath.Research.NatArithmeticHistory
