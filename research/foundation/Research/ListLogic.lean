import Research.PropositionalNegation

/-!
# Finite disjunctions for sequent translation

Order and repeated entries of a source sequent do not affect the available
proof transformations. These lemmas construct those transformations using
the actual core rules, rather than identifying expressions by fiat.
-/

open Lean4Lean

namespace VibeMath.Research.ListLogic

open LeanSyntax LeanTyping PropositionalRules ContextualLogic PropositionalNegation

/-- Right-associated disjunction of a list of core propositions, with falsehood as the empty case. -/
def disjunction : List VExpr → VExpr
  | [] => falseExpr
  | p :: rest => binary ``Or p (disjunction rest)

@[simp] theorem disjunction_lift (xs : List VExpr) :
    disjunction (xs.map VExpr.lift) = (disjunction xs).lift := by
  induction xs with
  | nil => rfl
  | cons p rest ih => simp [disjunction, ih]

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    {Γ : List VExpr} {p q r : VExpr}

include ordered S in
theorem or_cases_imp (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) (hr : env.HasType 0 Γ r propType)
    (hpq : env.HasType 0 Γ (binary ``Or p q) propType)
    (left : Derives env Γ (arrow p r)) (right : Derives env Γ (arrow q r)) :
    Derives env Γ (arrow (binary ``Or p q) r) := by
  apply Derives.imp_intro hpq
  have left' : Derives env (binary ``Or p q :: Γ) (arrow p.lift r.lift) := by
    simpa using left.weak ordered (binary ``Or p q)
  have right' : Derives env (binary ``Or p q :: Γ) (arrow q.lift r.lift) := by
    simpa using right.weak ordered (binary ``Or p q)
  exact .or_elim S (type_weak ordered hp) (type_weak ordered hq)
    (type_weak ordered hr) .hyp left' right'

include ordered S in
theorem left_imp (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow p (binary ``Or p q)) := by
  apply Derives.imp_intro hp
  exact .or_left S (type_weak ordered hp) (type_weak ordered hq) .hyp

include ordered S in
theorem right_imp (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow q (binary ``Or p q)) := by
  apply Derives.imp_intro hq
  exact .or_right S (type_weak ordered hp) (type_weak ordered hq) .hyp

include A in
theorem typed (xs : List VExpr) (h : ∀ p ∈ xs, env.HasType 0 Γ p propType) :
    env.HasType 0 Γ (disjunction xs) propType := by
  induction xs with
  | nil => exact A.false_typed Γ
  | cons p rest ih =>
    exact connective_typed A.or (h p (by simp))
      (ih (fun q hq => h q (by simp [hq])))

include ordered A S in
theorem member_imp (xs : List VExpr) (ht : ∀ q ∈ xs, env.HasType 0 Γ q propType)
    (h : p ∈ xs) : Derives env Γ (arrow p (disjunction xs)) := by
  induction xs with
  | nil => simp at h
  | cons q rest ih =>
    have hq := ht q (by simp)
    have hrest : ∀ r ∈ rest, env.HasType 0 Γ r propType := fun r hr => ht r (by simp [hr])
    rcases List.mem_cons.mp h with rfl | h
    · exact left_imp ordered S hq (typed A rest hrest)
    · exact imp_trans ordered (ht p (by simp [h])) (ih hrest h)
        (right_imp ordered S hq (typed A rest hrest))

include ordered A S in
theorem eliminate_imp (xs : List VExpr)
    (ht : ∀ p ∈ xs, env.HasType 0 Γ p propType)
    (hr : env.HasType 0 Γ r propType)
    (branches : ∀ p ∈ xs, Derives env Γ (arrow p r)) :
    Derives env Γ (arrow (disjunction xs) r) := by
  induction xs with
  | nil =>
    apply Derives.imp_intro (A.false_typed Γ)
    exact .absurd S (type_weak ordered hr) .hyp
  | cons p rest ih =>
    have hp := ht p (by simp)
    have hrest : ∀ q ∈ rest, env.HasType 0 Γ q propType := fun q hq => ht q (by simp [hq])
    exact or_cases_imp ordered S hp (typed A rest hrest) hr (typed A (p :: rest) ht)
      (branches p (by simp)) (ih hrest (fun q hq => branches q (by simp [hq])))

include ordered A S in
theorem map_imp (xs ys : List VExpr)
    (hx : ∀ p ∈ xs, env.HasType 0 Γ p propType)
    (hy : ∀ p ∈ ys, env.HasType 0 Γ p propType)
    (h : ∀ p ∈ xs, p ∈ ys) :
    Derives env Γ (arrow (disjunction xs) (disjunction ys)) :=
  eliminate_imp ordered A S xs hx (typed A ys hy)
    (fun p hp => member_imp ordered A S ys hy (h p hp))

include ordered A S in
theorem map_proof (xs ys : List VExpr)
    (hx : ∀ p ∈ xs, env.HasType 0 Γ p propType)
    (hy : ∀ p ∈ ys, env.HasType 0 Γ p propType)
    (h : ∀ p ∈ xs, p ∈ ys) (proof : Derives env Γ (disjunction xs)) :
    Derives env Γ (disjunction ys) :=
  (map_imp ordered A S xs ys hx hy h).imp_elim proof

end VibeMath.Research.ListLogic
