import Research.LeanSyntax

/-!
# Translation commutes with capture-avoiding substitution

This connects Foundation's actual rewriting operations to Lean4Lean's actual
substitution operations, including under arbitrarily nested quantifiers.
No target-theory assumptions are needed for these syntactic equalities.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.LeanSyntax

theorem term_bShift {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    term (Rew.bShift t) = (term t).lift := by
  induction t with
  | bvar i => simp [term, VExpr.lift, VExpr.liftN, liftVar, Nat.add_comm]
  | fvar impossible => nomatch impossible
  | func f args ih =>
    cases f <;> simp [Rew.func, term, binary, VExpr.lift, VExpr.liftN, ih]

/-- Only the source's in-scope variables need agree; the infinite Lean4Lean
substitution can behave arbitrarily at indices not occurring in the term. -/
theorem term_rew {n m : Nat} (t : Semiterm ℒₒᵣ Empty n)
    (ω : Rew ℒₒᵣ Empty n Empty m) (σ : VExpr.Subst)
    (agree : ∀ i : Fin n, term (ω (.bvar i)) = σ i.val) :
    term (ω t) = (term t).subst σ := by
  induction t with
  | bvar i => exact agree i
  | fvar impossible => nomatch impossible
  | func f args ih =>
    cases f <;> simp [Rew.func, term, binary, VExpr.subst, ih]

theorem relation_rew {arity n m : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n)
    (ω : Rew ℒₒᵣ Empty n Empty m) (σ : VExpr.Subst)
    (agree : ∀ i : Fin n, term (ω (.bvar i)) = σ i.val) :
    relation r (ω ∘ args) = (relation r args).subst σ := by
  cases r <;> simp [relation, binary, natType, VExpr.subst, term_rew _ ω σ agree]

private theorem lifted_agreement {n m : Nat}
    (ω : Rew ℒₒᵣ Empty n Empty m) (σ : VExpr.Subst)
    (agree : ∀ i : Fin n, term (ω (.bvar i)) = σ i.val) :
    ∀ i : Fin (n + 1), term (ω.q (.bvar i)) = σ.lift i.val := by
  intro i
  cases i using Fin.cases with
  | zero => simp [term, VExpr.Subst.lift]
  | succ i => simp [term_bShift, agree, VExpr.Subst.lift]

/-- The main theorem: rewriting before translation is exactly substitution
after translation, even beneath binders. -/
theorem formula_rew {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (ω : Rew ℒₒᵣ Empty n Empty m) (σ : VExpr.Subst)
    (agree : ∀ i : Fin n, term (ω (.bvar i)) = σ i.val) :
    formula (Semiformula.rewAux ω p) = (formula p).subst σ := by
  induction p generalizing m σ with
  | verum => rfl
  | falsum => rfl
  | rel r args => exact relation_rew r args ω σ agree
  | nrel r args =>
    simp only [Semiformula.rewAux, formula, notExpr, VExpr.subst, falseExpr]
    rw [relation_rew r args ω σ agree]
  | and p q ihp ihq =>
    simp [Semiformula.rewAux, formula, binary, VExpr.subst, ihp ω σ agree, ihq ω σ agree]
  | or p q ihp ihq =>
    simp [Semiformula.rewAux, formula, binary, VExpr.subst, ihp ω σ agree, ihq ω σ agree]
  | all p ih =>
    simp [Semiformula.rewAux, formula, natType, VExpr.subst,
      ih ω.q σ.lift (lifted_agreement ω σ agree)]
  | exs p ih =>
    simp [Semiformula.rewAux, formula, natType, VExpr.subst,
      ih ω.q σ.lift (lifted_agreement ω σ agree)]

/-- Adding a fresh inner number variable lifts every translated free index. -/
theorem formula_bShift {n : Nat} (p : Semisentence ℒₒᵣ n) :
    formula (Rew.bShift ▹ p) = (formula p).lift := by
  change formula (Semiformula.rewAux Rew.bShift p) = (formula p).lift
  have h := formula_rew p Rew.bShift (VExpr.Subst.id.lift_r Lean4Lean.Lift.refl.skip) (by
    intro i
    simp [term, VExpr.Subst.id, VExpr.Subst.lift_r, VExpr.lift'])
  simpa [← VExpr.lift'_subst, VExpr.lift_eq_lift'] using h

/-- Instantiate the newest bound variable and retain the outer variables. -/
def instantiate {n : Nat} (p : Semisentence ℒₒᵣ (n + 1))
    (t : Semiterm ℒₒᵣ Empty n) : Semisentence ℒₒᵣ n :=
  p.subst (Fin.cons t Semiterm.bvar)

theorem formula_instantiate {n : Nat} (p : Semisentence ℒₒᵣ (n + 1))
    (t : Semiterm ℒₒᵣ Empty n) :
    formula (instantiate p t) = (formula p).inst (term t) := by
  rw [VExpr.inst_eq]
  apply formula_rew p (Rew.subst (Fin.cons t Semiterm.bvar)) (VExpr.Subst.one (term t))
  intro i
  cases i using Fin.cases <;> simp [term, VExpr.Subst.one, VExpr.Subst.cons, VExpr.Subst.id]

/-- Adding unused outer variable slots does not change the translated expression. -/
theorem formula_castLE {n m : Nat} (p : Semisentence ℒₒᵣ n) (h : n ≤ m) :
    formula (Semiformula.rewAux (Rew.castLE h) p) = formula p := by
  have hs := formula_rew p (Rew.castLE h) VExpr.Subst.id (by
    intro i
    simp [Rew.castLE, term, VExpr.Subst.id])
  simpa using hs

#print axioms formula_rew
#print axioms formula_instantiate

end VibeMath.Research.LeanSyntax
