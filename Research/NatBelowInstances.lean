import Research.NatBelowReduction

/-! Instantiate the proved Nat.below equations at arbitrary universe levels
and typed motives, including the closed level used by native arithmetic. -/

open Lean4Lean

namespace VibeMath.Research.NatBelowInstances

open NatBelowDefinition (number below)
open NatBelowReduction (motiveType zero)

/-- The universe `max 1 u` of a history for results in universe `u`. -/
def level (u : VLevel) : VLevel := .max (.succ .zero) u

/-- Apply `Nat.below` at the supplied universe, motive, and natural-number index. -/
def application (u : VLevel) (m n : VExpr) : VExpr := .app (.app (.const ``Nat.below [u]) m) n

/-- Form a product of a new result in universe `u` and its preceding history in `max 1 u`. -/
def product (u : VLevel) (A B : VExpr) : VExpr := .app (.app (.const ``PProd [u, level u]) A) B

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (punit : env.constants ``PUnit = some ProductAdmission.punitConstant)
    (pprod : env.constants ``PProd = some ProductAdmission.pprodConstant)

include nat in
private theorem motive_type : env.HasType 1 [] motiveType
    (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
  VEnv.HasType.forallE (VEnv.HasType.const nat (by decide) rfl) (VEnv.HasType.sort (by decide))

include nat zeroLookup succLookup recLookup punit pprod in
theorem zero_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.zeroEquation)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u))) :
    env.IsDefEq U Γ (application u m zero) (.const ``PUnit [level u]) (.sort (level u)) := by
  have source := NatBelowReduction.zero_rule nat zeroLookup succLookup recLookup punit pprod ordered
    (Γ := [motiveType]) ⟨trivial, _, motive_type nat⟩ equation recEquation
    (show env.HasType 1 [motiveType] (.bvar 0) motiveType by type_tac)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args : VEnv.Ctx.SubstEq env U Γ (VExpr.Subst.id.cons m) (VExpr.Subst.id.cons m)
      ([motiveType].map (VExpr.instL [u])) :=
    .cons .nil ((motive_type nat).instL levels) hm
  have out := (source.instL levels).subst ordered args contextWF
  simpa [application, level, NatBelowReduction.application, NatBelowReduction.unitType,
    NatBelowDefinition.level, zero, VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

include nat zeroLookup succLookup recLookup punit pprod in
theorem succ_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m n : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs below.toDefEq) (recEquation : env.defeqs NatAdmission.succEquation)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) :
    env.IsDefEq U Γ (application u m (NatRecursorReduction.successor n))
      (product u (.app m n) (application u m n)) (.sort (level u)) := by
  have source := NatBelowReduction.succ_rule nat zeroLookup succLookup recLookup punit pprod ordered
    (Γ := [number, motiveType]) ⟨⟨trivial, _, motive_type nat⟩, _, by type_tac⟩ equation recEquation
    (show env.HasType 1 [number, motiveType] (.bvar 1) motiveType by type_tac)
    (show env.HasType 1 [number, motiveType] (.bvar 0) number by type_tac)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args : VEnv.Ctx.SubstEq env U Γ ((VExpr.Subst.id.cons m).cons n) ((VExpr.Subst.id.cons m).cons n)
      ([number, motiveType].map (VExpr.instL [u])) :=
    .cons (.cons .nil ((motive_type nat).instL levels) hm) (VEnv.HasType.const nat (by simp) rfl) hn
  have out := (source.instL levels).subst ordered args contextWF
  simpa [application, product, level, NatBelowReduction.application, NatBelowReduction.product,
    NatBelowDefinition.level, NatRecursorReduction.successor, VExpr.instL, VLevel.inst,
    VExpr.subst, VExpr.Subst.cons] using out

/-- The explicit primitive-recursive expansion of `Nat.below` at an arbitrary universe and motive. -/
def computation (u : VLevel) (m n : VExpr) : VExpr :=
  NatRecursorReduction.recursorAt (.succ (level u)) (.lam number (.sort (level u)))
    (.const ``PUnit [level u])
    (.lam number (.lam (.sort (level u)) (product u (.app (m.liftN 2) (.bvar 1)) (.bvar 0)))) n

include nat zeroLookup succLookup recLookup punit pprod in
theorem unfold_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m n : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs below.toDefEq)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hn : env.HasType U Γ n number) :
    env.IsDefEq U Γ (application u m n) (computation u m n) (.sort (level u)) := by
  have source := NatBelowReduction.unfold_rule nat zeroLookup succLookup recLookup punit pprod ordered
    (Γ := [number, motiveType]) equation
    (show env.HasType 1 [number, motiveType] (.bvar 1) motiveType by type_tac)
    (show env.HasType 1 [number, motiveType] (.bvar 0) number by type_tac)
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args : VEnv.Ctx.SubstEq env U Γ ((VExpr.Subst.id.cons m).cons n) ((VExpr.Subst.id.cons m).cons n)
      ([number, motiveType].map (VExpr.instL [u])) :=
    .cons (.cons .nil ((motive_type nat).instL levels) hm) (VEnv.HasType.const nat (by simp) rfl) hn
  have out := (source.instL levels).subst ordered args contextWF
  simpa [application, computation, product, level, NatBelowReduction.application, NatBelowReduction.computation,
    NatBelowReduction.branch, NatBelowReduction.unitType, NatBelowDefinition.motive, NatBelowDefinition.level,
    NatRecursorReduction.recursorAt, number, VExpr.instL, VLevel.inst, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN] using out

end VibeMath.Research.NatBelowInstances
