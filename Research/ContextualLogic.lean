import Research.ClassicalRules
import Research.ExistentialRules

/-!
# Natural deduction with actual core proof witnesses

`Derives` hides a proof term existentially, but every rule below constructs one
using Lean4Lean's typing judgment. Context extension explicitly lifts formulas;
it is never a new axiom asserting that native Lean proofs translate.
-/

open Lean4Lean

namespace VibeMath.Research.ContextualLogic

open LeanSyntax LeanTyping PropositionalRules

/-- There exists a core proof term of `p` in local context `Γ`, with no universe parameters. -/
def Derives (env : VEnv) (Γ : List VExpr) (p : VExpr) : Prop :=
  ∃ proof, env.HasType 0 Γ proof p

@[simp] theorem arrow_false (p : VExpr) : arrow p falseExpr = notExpr p := rfl

@[simp] theorem lift_not (p : VExpr) : (notExpr p).lift = notExpr p.lift := rfl

@[simp] theorem lift_binary (name : Lean.Name) (p q : VExpr) :
    (binary name p q).lift = binary name p.lift q.lift := rfl

@[simp] theorem lift_arrow (p q : VExpr) : (arrow p q).lift = arrow p.lift q.lift := by
  simp [arrow, VExpr.liftN, VExpr.liftN'_liftN_lo, VExpr.liftN_liftN]

@[simp] theorem lift_false : falseExpr.lift = falseExpr := rfl
@[simp] theorem lift_true : trueExpr.lift = trueExpr := rfl
@[simp] theorem lift_prop : propType.lift = propType := rfl
@[simp] theorem lift_nat : natType.lift = natType := rfl

namespace Derives

variable {env : VEnv} {Γ : List VExpr} {p q r : VExpr}

theorem hyp : Derives env (p :: Γ) p.lift := ⟨.bvar 0, .bvar .zero⟩

theorem weak (ordered : env.Ordered) (h : Derives env Γ p) (extra : VExpr) :
    Derives env (extra :: Γ) p.lift := by
  obtain ⟨proof, hp⟩ := h
  exact ⟨proof.lift, hp.weak ordered⟩

theorem imp_intro (hp : env.HasType 0 Γ p propType)
    (h : Derives env (p :: Γ) q.lift) : Derives env Γ (arrow p q) := by
  obtain ⟨proof, hproof⟩ := h
  exact ⟨.lam p proof, implication_intro hp hproof⟩

theorem imp_elim (hf : Derives env Γ (arrow p q)) (ha : Derives env Γ p) :
    Derives env Γ q := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨a, ha⟩ := ha
  exact ⟨.app f a, implication_elim hf ha⟩

theorem not_intro (hp : env.HasType 0 Γ p propType)
    (h : Derives env (p :: Γ) falseExpr) : Derives env Γ (notExpr p) :=
  imp_intro (q := falseExpr) hp h

theorem not_elim (hn : Derives env Γ (notExpr p)) (hp : Derives env Γ p) :
    Derives env Γ falseExpr := imp_elim hn hp

theorem truth (S : PropositionalRules.Signature env) : Derives env Γ trueExpr :=
  ⟨_, S.truth_intro⟩

theorem absurd (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (h : Derives env Γ falseExpr) :
    Derives env Γ p := by
  obtain ⟨proof, hproof⟩ := h
  exact ⟨_, S.falsity_elim hp hproof⟩

theorem and_intro (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (ha : Derives env Γ p) (hb : Derives env Γ q) : Derives env Γ (binary ``And p q) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact ⟨_, S.and_intro hp hq ha hb⟩

theorem and_left (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : Derives env Γ (binary ``And p q)) : Derives env Γ p := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, S.and_left hp hq ha⟩

theorem and_right (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : Derives env Γ (binary ``And p q)) : Derives env Γ q := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, S.and_right hp hq ha⟩

theorem or_left (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : Derives env Γ p) : Derives env Γ (binary ``Or p q) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, S.or_left hp hq ha⟩

theorem or_right (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : Derives env Γ q) : Derives env Γ (binary ``Or p q) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, S.or_right hp hq ha⟩

theorem or_elim (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (hr : env.HasType 0 Γ r propType)
    (hm : Derives env Γ (binary ``Or p q))
    (hl : Derives env Γ (arrow p r)) (hrr : Derives env Γ (arrow q r)) :
    Derives env Γ r := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨l, hl⟩ := hl
  obtain ⟨rr, hrr⟩ := hrr
  exact ⟨_, S.or_elim hp hq hr hm hl hrr⟩

theorem em (S : PropositionalRules.Signature env)
    (hp : env.HasType 0 Γ p propType) : Derives env Γ (binary ``Or p (notExpr p)) :=
  ⟨_, S.excluded_middle hp⟩

theorem dne (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (S : PropositionalRules.Signature env) (hp : env.HasType 0 Γ p propType)
    (h : Derives env Γ (notExpr (notExpr p))) : Derives env Γ p := by
  obtain ⟨proof, hproof⟩ := h
  exact ⟨_, ClassicalRules.double_negation_elim ordered A S hp hproof⟩

end Derives

theorem connective_typed {env : VEnv} {Γ : List VExpr} {p q : VExpr}
    {name : Lean.Name}
    (hc : env.constants name = some ⟨0, binaryConnective⟩)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType) :
    env.HasType 0 Γ (binary name p q) propType := by
  have h : env.HasType 0 Γ (.const name []) binaryConnective :=
    .constDF hc (by simp) (by simp) rfl .nil
  exact .appDF (.appDF h hp) hq

theorem type_weak {env : VEnv} (ordered : env.Ordered) {Γ : List VExpr}
    {p extra : VExpr} (hp : env.HasType 0 Γ p propType) :
    env.HasType 0 (extra :: Γ) p.lift propType := hp.weak ordered

end VibeMath.Research.ContextualLogic
