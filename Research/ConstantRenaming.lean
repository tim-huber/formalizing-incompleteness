import Lean4Lean.Theory.Typing.Lemmas

/-!
Uniform renaming of global constants preserves every core inference rule.
Bound variables and universe parameters are untouched. This is a prerequisite
for combining declaration histories with conflicting private names, not yet
an amalgamation theorem or a claim that arbitrary renamings respect the policy.
-/

open Lean4Lean

namespace VibeMath.Research.ConstantRenaming

variable (ρ : Lean.Name → Lean.Name)

/-- Rename constant references recursively while preserving bound-variable indices and universe
expressions. -/
def expr : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n us => .const (ρ n) us
  | .app f a => .app (expr f) (expr a)
  | .lam A b => .lam (expr A) (expr b)
  | .forallE A b => .forallE (expr A) (expr b)

/-- Rename constant references in a header's type, preserving its universe-parameter count. -/
def constant (ci : VConstant) : VConstant := ⟨ci.uvars, expr ρ ci.type⟩

/-- Rename all three expressions of a reduction equation with the same constant-name map. -/
def equation (df : VDefEq) : VDefEq :=
  ⟨df.uvars, expr ρ df.lhs, expr ρ df.rhs, expr ρ df.type⟩

@[simp] theorem liftN (e : VExpr) (n k : Nat) :
    expr ρ (e.liftN n k) = (expr ρ e).liftN n k := by
  induction e generalizing k <;> simp [expr, VExpr.liftN, *]

@[simp] theorem instL (e : VExpr) (us : List VLevel) :
    expr ρ (e.instL us) = (expr ρ e).instL us := by
  induction e <;> simp [expr, VExpr.instL, *]

@[simp] theorem instVar (i : Nat) (a : VExpr) (k : Nat) :
    expr ρ (VExpr.instVar i a k) = VExpr.instVar i (expr ρ a) k := by
  unfold VExpr.instVar
  split
  · rfl
  · split
    · exact liftN ρ a k 0
    · rfl

@[simp] theorem inst (e a : VExpr) (k : Nat) :
    expr ρ (e.inst a k) = (expr ρ e).inst (expr ρ a) k := by
  induction e generalizing k <;> simp [expr, VExpr.inst, *]

@[simp] theorem closed (e : VExpr) (k : Nat) :
    (expr ρ e).ClosedN k ↔ e.ClosedN k := by
  induction e generalizing k <;> simp [expr, VExpr.ClosedN, *]

theorem lookup {Γ : List VExpr} {i : Nat} {A : VExpr} (h : Lookup Γ i A) :
    Lookup (Γ.map (expr ρ)) i (expr ρ A) := by
  induction h with
  | zero => simpa only [List.map_cons, VExpr.lift, liftN] using (Lookup.zero (Γ := _))
  | succ _ ih => simpa only [List.map_cons, VExpr.lift, liftN] using Lookup.succ ih

/-- The exact environment observations needed to transport a core derivation. -/
structure Maps (source target : VEnv) : Prop where
  constants : ∀ {name ci}, source.constants name = some ci →
    target.constants (ρ name) = some (constant ρ ci)
  equations : ∀ {df}, source.defeqs df → target.defeqs (equation ρ df)

theorem equality {source target : VEnv} (hm : Maps ρ source target)
    {U : Nat} {Γ : List VExpr} {a b A : VExpr} (h : source.IsDefEq U Γ a b A) :
    target.IsDefEq U (Γ.map (expr ρ)) (expr ρ a) (expr ρ b) (expr ρ A) := by
  induction h with
  | bvar h => exact .bvar (lookup ρ h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF h₁ h₂ he => exact .sortDF h₁ h₂ he
  | constDF hc h₁ h₂ hl he =>
    simpa only [expr, instL, constant] using
      (VEnv.IsDefEq.constDF (hm.constants hc) h₁ h₂ hl he)
  | appDF _ _ ih₁ ih₂ =>
    simpa only [expr, inst] using VEnv.IsDefEq.appDF ih₁ ih₂
  | lamDF _ _ ih₁ ih₂ => exact .lamDF ih₁ ih₂
  | forallEDF _ _ ih₁ ih₂ => exact .forallEDF ih₁ ih₂
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF ih₁ ih₂
  | beta _ _ ih₁ ih₂ =>
    simpa only [expr, inst] using VEnv.IsDefEq.beta ih₁ ih₂
  | eta _ ih =>
    simpa only [expr, VExpr.lift, liftN] using VEnv.IsDefEq.eta ih
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | extra hd hw hl =>
    simpa only [equation, instL] using VEnv.IsDefEq.extra (hm.equations hd) hw hl

theorem typing {source target : VEnv} (hm : Maps ρ source target)
    {U : Nat} {Γ : List VExpr} {e A : VExpr} (h : source.HasType U Γ e A) :
    target.HasType U (Γ.map (expr ρ)) (expr ρ e) (expr ρ A) := equality ρ hm h

theorem constant_wf {source target : VEnv} (hm : Maps ρ source target)
    {ci : VConstant} (h : ci.WF source) : (constant ρ ci).WF target := by
  obtain ⟨u, h⟩ := h
  exact ⟨u, typing ρ hm h⟩

theorem equation_wf {source target : VEnv} (hm : Maps ρ source target)
    {df : VDefEq} (h : df.WF source) : (equation ρ df).WF target :=
  ⟨typing ρ hm h.1, typing ρ hm h.2⟩

end VibeMath.Research.ConstantRenaming
