import Research.NegationTranslation

/-!
Connect Foundation's implication (a disjunction in negation normal form)
with the native function type used by the Nat induction construction.
-/

open Lean4Lean FFL FFL.FirstOrder

namespace VibeMath.Research.ImplicationTranslation

open LeanSyntax LeanTyping PropositionalRules ContextualLogic PropositionalNegation
open LeanTyping.Signature ExistentialRules

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    {Γ : List VExpr} {p q : VExpr}

include ordered in
/-- Native implication is contravariant in its premise and covariant in its conclusion. -/
theorem arrow_map {r s : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (hr : env.HasType 0 Γ r propType)
    (hrp : Derives env Γ (arrow r p)) (hqs : Derives env Γ (arrow q s)) :
    Derives env Γ (arrow (arrow p q) (arrow r s)) := by
  apply Derives.imp_intro (ClassicalRules.arrow_typed ordered hp hq)
  simp only [lift_arrow]
  have hrp' : Derives env (arrow p q :: Γ) (arrow r.lift p.lift) := by
    simpa using hrp.weak ordered (arrow p q)
  have hpq' : Derives env (arrow p q :: Γ) (arrow p.lift q.lift) := by
    simpa using (Derives.hyp (env := env) (Γ := Γ) (p := arrow p q))
  have hqs' : Derives env (arrow p q :: Γ) (arrow q.lift s.lift) := by
    simpa using hqs.weak ordered (arrow p q)
  exact imp_trans ordered (type_weak ordered hr) hrp'
    (imp_trans ordered (type_weak ordered hp) hpq' hqs')

include ordered A S in
theorem or_not_to_imp (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : Derives env Γ (binary ``Or (notExpr p) q)) : Derives env Γ (arrow p q) := by
  apply Derives.imp_intro hp
  have major : Derives env (p :: Γ) (binary ``Or (notExpr p.lift) q.lift) := by
    simpa using h.weak ordered p
  have left : Derives env (p :: Γ) (arrow (notExpr p.lift) q.lift) := by
    apply Derives.imp_intro (A.not_typed (type_weak ordered hp))
    have old : Derives env (notExpr p.lift :: p :: Γ) p.lift.lift :=
      Derives.hyp.weak ordered (notExpr p.lift)
    exact .absurd S (type_weak ordered (type_weak ordered hq))
      (Derives.hyp.not_elim old)
  exact .or_elim S (A.not_typed (type_weak ordered hp)) (type_weak ordered hq)
    (type_weak ordered hq) major left (imp_refl (type_weak ordered hq))

include ordered A S in
theorem imp_to_or_not (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : Derives env Γ (arrow p q)) : Derives env Γ (binary ``Or (notExpr p) q) := by
  have left : Derives env Γ (arrow p (binary ``Or (notExpr p) q)) := by
    apply Derives.imp_intro hp
    have h' : Derives env (p :: Γ) (arrow p.lift q.lift) := by simpa using h.weak ordered p
    exact .or_right S (A.not_typed (type_weak ordered hp)) (type_weak ordered hq)
      (h'.imp_elim .hyp)
  have right : Derives env Γ (arrow (notExpr p) (binary ``Or (notExpr p) q)) := by
    apply Derives.imp_intro (A.not_typed hp)
    exact .or_left S (A.not_typed (type_weak ordered hp)) (type_weak ordered hq) .hyp
  exact .or_elim S hp (A.not_typed hp) (connective_typed A.or (A.not_typed hp) hq)
    (.em S hp) left right

include ordered A S in
/-- The conversion itself is a core proof, so it can be weakened into larger contexts. -/
theorem or_not_to_imp_internal
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow (binary ``Or (notExpr p) q) (arrow p q)) := by
  apply Derives.imp_intro (connective_typed A.or (A.not_typed hp) hq)
  simpa using or_not_to_imp ordered A S (type_weak ordered hp) (type_weak ordered hq)
    (show Derives env (binary ``Or (notExpr p) q :: Γ)
      (binary ``Or (notExpr p.lift) q.lift) from .hyp)

include ordered A S in
theorem imp_to_or_not_internal
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow (arrow p q) (binary ``Or (notExpr p) q)) := by
  apply Derives.imp_intro (ClassicalRules.arrow_typed ordered hp hq)
  simpa using imp_to_or_not ordered A S (type_weak ordered hp) (type_weak ordered hq)
    (show Derives env (arrow p q :: Γ) (arrow p.lift q.lift) from
      by simpa using (Derives.hyp (env := env) (Γ := Γ) (p := arrow p q)))

include ordered A S in
theorem to_native_internal
    (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    {n : Nat} (p q : Semisentence ℒₒᵣ n) :
    Derives env (natContext n) (arrow (formula (.or (∼p) q))
      (arrow (formula p) (formula q))) := by
  exact imp_trans ordered (A.formula_typed (.or (∼p) q))
    (or_map ordered A S (A.formula_typed (∼p)) (A.formula_typed q)
      (A.not_typed (A.formula_typed p)) (A.formula_typed q)
      (NegationTranslation.reverse_implication ordered A S elimType p)
      (imp_refl (A.formula_typed q)))
    (or_not_to_imp_internal ordered A S (A.formula_typed p) (A.formula_typed q))

include ordered A S in
theorem from_native_internal
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    {n : Nat} (p q : Semisentence ℒₒᵣ n) :
    Derives env (natContext n) (arrow (arrow (formula p) (formula q))
      (formula (.or (∼p) q))) := by
  exact imp_trans ordered (ClassicalRules.arrow_typed ordered
      (A.formula_typed p) (A.formula_typed q))
    (imp_to_or_not_internal ordered A S (A.formula_typed p) (A.formula_typed q))
    (or_map ordered A S (A.not_typed (A.formula_typed p)) (A.formula_typed q)
      (A.formula_typed (∼p)) (A.formula_typed q)
      (NegationTranslation.negation_implication ordered A S introType p)
      (imp_refl (A.formula_typed q)))

include ordered A S in
theorem to_native
    (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    {n : Nat} (p q : Semisentence ℒₒᵣ n)
    (h : Derives env (natContext n) (formula (.or (∼p) q))) :
    Derives env (natContext n) (arrow (formula p) (formula q)) := by
  apply or_not_to_imp ordered A S (A.formula_typed p) (A.formula_typed q)
  have hm := or_map ordered A S (A.formula_typed (∼p)) (A.formula_typed q)
    (A.not_typed (A.formula_typed p)) (A.formula_typed q)
    (NegationTranslation.reverse_implication ordered A S elimType p)
    (imp_refl (A.formula_typed q))
  exact hm.imp_elim h

include ordered A S in
theorem from_native
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    {n : Nat} (p q : Semisentence ℒₒᵣ n)
    (h : Derives env (natContext n) (arrow (formula p) (formula q))) :
    Derives env (natContext n) (formula (.or (∼p) q)) := by
  have hm := or_map ordered A S (A.not_typed (A.formula_typed p)) (A.formula_typed q)
    (A.formula_typed (∼p)) (A.formula_typed q)
    (NegationTranslation.negation_implication ordered A S introType p)
    (imp_refl (A.formula_typed q))
  exact hm.imp_elim (imp_to_or_not ordered A S (A.formula_typed p) (A.formula_typed q) h)

end VibeMath.Research.ImplicationTranslation
