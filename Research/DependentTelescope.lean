import Research.BinderTyping
import Research.GeneratedEquations

/-! Dependent binder telescopes for general inductive generation.
Domains are stored in declaration order. Each domain lives under the preceding
domains, so it may depend on all earlier fields. The final result lives under
the complete telescope. No fixed arity or uniform universe is imposed here.
-/

open Lean4Lean

namespace VibeMath.Research.DependentTelescope

/-- Extend the newest-first local context by a declaration-order telescope. -/
def context : List VExpr → List VExpr → List VExpr
  | Γ, [] => Γ
  | Γ, A :: rest => context (A :: Γ) rest

/-- Dependent function type, with every domain interpreted under earlier binders. -/
def foralls : List VExpr → VExpr → VExpr
  | [], result => result
  | A :: rest, result => .forallE A (foralls rest result)

/-- Abstract a term over the same dependent domains. -/
def lambdas : List VExpr → VExpr → VExpr
  | [], value => value
  | A :: rest, value => .lam A (lambdas rest value)

/-- Apply a function to each newly bound variable, weakening it at each binder. -/
def applyFresh : List VExpr → VExpr → VExpr
  | [], f => f
  | _ :: rest, f => applyFresh rest (.app f.lift (.bvar 0))

/-- Each domain is a type in the context supplied by its predecessors. -/
def WellFormed (env : VEnv) (U : Nat) : List VExpr → List VExpr → Prop
  | _, [] => True
  | Γ, A :: rest => env.IsType U Γ A ∧ WellFormed env U (A :: Γ) rest

theorem context_eq_reverse (Γ domains : List VExpr) :
    context Γ domains = domains.reverse ++ Γ := by
  induction domains generalizing Γ <;> simp [context, *, List.append_assoc]

theorem context_append (Γ first second : List VExpr) :
    context Γ (first ++ second) = context (context Γ first) second := by
  induction first generalizing Γ <;> simp only [List.nil_append, List.cons_append, context, *]

theorem foralls_append (first second : List VExpr) (B : VExpr) :
    foralls (first ++ second) B = foralls first (foralls second B) := by
  induction first <;> simp only [List.nil_append, List.cons_append, foralls, *]

theorem lambdas_append (first second : List VExpr) (b : VExpr) :
    lambdas (first ++ second) b = lambdas first (lambdas second b) := by
  induction first <;> simp only [List.nil_append, List.cons_append, lambdas, *]

theorem applyFresh_append (first second : List VExpr) (f : VExpr) :
    applyFresh (first ++ second) f = applyFresh second (applyFresh first f) := by
  induction first generalizing f <;> simp only [List.nil_append, List.cons_append, applyFresh, *]

variable {env : VEnv} {U : Nat} {Γ domains : List VExpr} {f b B : VExpr}

/-- Any well-formed dependent telescope can close a type in its final context. -/
theorem foralls_typed (hw : WellFormed env U Γ domains)
    (hb : env.IsType U (context Γ domains) B) : env.IsType U Γ (foralls domains B) := by
  induction domains generalizing Γ with
  | nil => exact hb
  | cons A rest ih =>
    obtain ⟨u, ha⟩ := hw.1
    obtain ⟨v, htail⟩ := ih hw.2 hb
    exact ⟨_, VEnv.HasType.forallE ha htail⟩

/-- Type inversion recovers every domain obligation and the final result type. -/
theorem foralls_inversion (henv : env.Ordered) (hb : env.IsType U Γ (foralls domains B)) :
    WellFormed env U Γ domains ∧ env.IsType U (context Γ domains) B := by
  induction domains generalizing Γ with
  | nil => exact ⟨trivial, hb⟩
  | cons A rest ih =>
    obtain ⟨ha, ht⟩ := hb.forallE_inv henv
    obtain ⟨hr, hb⟩ := ih ht
    exact ⟨⟨ha, hr⟩, hb⟩

/-- Lambda closure retains all dependencies on the preceding fields. -/
theorem lambdas_typed (hw : WellFormed env U Γ domains)
    (hb : env.HasType U (context Γ domains) b B) :
    env.HasType U Γ (lambdas domains b) (foralls domains B) := by
  induction domains generalizing Γ with
  | nil => exact hb
  | cons A rest ih =>
    obtain ⟨u, ha⟩ := hw.1
    exact VEnv.HasType.lam ha (ih hw.2 hb)

/-- Apply all the fields of an arbitrary dependent constructor telescope.
The resulting type is its literal final codomain, without a substitution premise. -/
theorem applyFresh_typed (henv : env.Ordered) (hf : env.HasType U Γ f (foralls domains B)) :
    env.HasType U (context Γ domains) (applyFresh domains f) B := by
  induction domains generalizing Γ f with
  | nil => exact hf
  | cons A rest ih => exact ih (BinderTyping.apply_fresh henv hf)

theorem wellFormed_append (first second : List VExpr) :
    WellFormed env U Γ (first ++ second) ↔
      WellFormed env U Γ first ∧ WellFormed env U (context Γ first) second := by
  induction first generalizing Γ <;> simp [WellFormed, context, *, and_assoc]

/-- Both equation sides close over the entire dependent telescope. -/
theorem body_typed {body : GeneratedEquations.Body} (hw : WellFormed env U Γ domains)
    (hb : body.Typed env U (context Γ domains)) :
    (⟨lambdas domains body.lhs, lambdas domains body.rhs,
      foralls domains body.type⟩ : GeneratedEquations.Body).Typed env U Γ :=
  ⟨lambdas_typed hw hb.1, lambdas_typed hw hb.2⟩

/-- Raise a free-variable cutoff once for each earlier domain. -/
def lift (n : Nat) : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, A :: rest => A.liftN n k :: lift n (k + 1) rest

/-- Substitute under all earlier domains, preserving each domain's local indices. -/
def instantiate (a : VExpr) : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, A :: rest => A.inst a k :: instantiate a (k + 1) rest

theorem lift_length (n k : Nat) (domains : List VExpr) : (lift n k domains).length = domains.length := by
  induction domains generalizing k <;> simp [lift, *]

theorem instantiate_length (a : VExpr) (k : Nat) (domains : List VExpr) :
    (instantiate a k domains).length = domains.length := by
  induction domains generalizing k <;> simp [instantiate, *]

/-- Weakening a dependent telescope shifts its final codomain beneath every binder. -/
theorem foralls_lift (domains : List VExpr) (B : VExpr) (n k : Nat) :
    (foralls domains B).liftN n k = foralls (lift n k domains) (B.liftN n (k + domains.length)) := by
  induction domains generalizing k <;>
    simp [foralls, lift, VExpr.liftN, *, Nat.add_comm, Nat.add_left_comm]

theorem lambdas_lift (domains : List VExpr) (b : VExpr) (n k : Nat) :
    (lambdas domains b).liftN n k = lambdas (lift n k domains) (b.liftN n (k + domains.length)) := by
  induction domains generalizing k <;>
    simp [lambdas, lift, VExpr.liftN, *, Nat.add_comm, Nat.add_left_comm]

/-- Substitution traverses the exact same dependent binder structure as generation. -/
theorem foralls_instantiate (domains : List VExpr) (B a : VExpr) (k : Nat) :
    (foralls domains B).inst a k =
      foralls (instantiate a k domains) (B.inst a (k + domains.length)) := by
  induction domains generalizing k <;>
    simp [foralls, instantiate, VExpr.inst, *, Nat.add_comm, Nat.add_left_comm]

theorem lambdas_instantiate (domains : List VExpr) (b a : VExpr) (k : Nat) :
    (lambdas domains b).inst a k =
      lambdas (instantiate a k domains) (b.inst a (k + domains.length)) := by
  induction domains generalizing k <;>
    simp [lambdas, instantiate, VExpr.inst, *, Nat.add_comm, Nat.add_left_comm]

theorem foralls_levels (domains : List VExpr) (B : VExpr) (us : List VLevel) :
    (foralls domains B).instL us = foralls (domains.map (VExpr.instL us)) (B.instL us) := by
  induction domains <;> simp [foralls, VExpr.instL, *]

theorem lambdas_levels (domains : List VExpr) (b : VExpr) (us : List VLevel) :
    (lambdas domains b).instL us = lambdas (domains.map (VExpr.instL us)) (b.instL us) := by
  induction domains <;> simp [lambdas, VExpr.instL, *]

end VibeMath.Research.DependentTelescope
