import Research.InductionFormula
import Research.UniversalClosure

open FFL FFL.FirstOrder FFL.FirstOrder.Rewriting Lean4Lean

namespace VibeMath.Research.SourceInduction

open LeanSyntax SourceValuations InductionFormula

private theorem subst_cons_bShift {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    (Rew.subst (Fin.cons t Semiterm.bvar)).comp Rew.bShift =
      (Rew.id : Rew ℒₒᵣ Empty n Empty n) := by
  ext i
  · simp [Rew.comp_app]
  · exact Empty.elim i

private theorem insert_bShift {n : Nat} :
    (Rew.bShift.q : Rew ℒₒᵣ Empty (n + 1) Empty (n + 2)).comp Rew.bShift =
      Rew.bShift.comp Rew.bShift := by
  ext i
  · simp [Rew.comp_app]
  · exact Empty.elim i

theorem rewrite_next {n : Nat} (v : Valuation n) (t : SyntacticSemiterm ℒₒᵣ 1) :
    (rewrite v).q.comp (Rew.subst ![t]) =
      (Rew.subst (Fin.cons ((rewrite v).q t) Semiterm.bvar)).comp
        (Rew.bShift.q.comp (rewrite v).q) := by
  ext i
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [Rew.comp_app]
  · simp only [Rew.comp_app, Rew.subst_fvar, Rew.q_fvar]
    have hi := congrArg (fun ω : Rew ℒₒᵣ Empty n Empty (n + 2) =>
      ω ((rewrite v) (.fvar i))) (insert_bShift (n := n))
    simp only [Rew.comp_app] at hi
    rw [hi]
    exact (congrArg (fun ω : Rew ℒₒᵣ Empty (n + 1) Empty (n + 1) =>
      ω (Rew.bShift ((rewrite v) (.fvar i))))
      (subst_cons_bShift ((rewrite v).q t))).symm

theorem close_next {n : Nat} (v : Valuation n) (p : Semiproposition ℒₒᵣ 1)
    (t : SyntacticSemiterm ℒₒᵣ 1) :
    (rewrite v).q ▹ (p.subst ![t]) = replace ((rewrite v).q ▹ p) ((rewrite v).q t) := by
  change (rewrite v).q ▹ (Rew.subst ![t] ▹ p) =
    Rew.subst (Fin.cons ((rewrite v).q t) Semiterm.bvar) ▹
      (Rew.bShift.q ▹ ((rewrite v).q ▹ p))
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app,
    ← TransitiveRewriting.comp_app, rewrite_next]
  rfl

theorem close_succInd {n : Nat} (v : Valuation n) (p : Semiproposition ℒₒᵣ 1) :
    close v (Arithmetic.succInd p) = inductionFormula ((rewrite v).q ▹ p) := by
  have hb := close_instance v p (.func .zero ![])
  have hn := close_next v p (.func .add ![.bvar 0, .func .one ![]])
  simp [Arithmetic.succInd, close, Semiterm.numeral, Semiterm.Operator.numeral,
    Semiterm.Operator.const, Semiterm.Operator.operator, Semiterm.Operator.Zero.term_eq,
    Semiterm.Operator.One.term_eq, Semiterm.Operator.Add.term_eq, Rew.func]
  change Semiformula.or (∼close v (p.subst ![.func .zero ![]]))
    (.or (∼Semiformula.all (.or (∼((rewrite v).q ▹ p))
      ((rewrite v).q ▹ p.subst ![.func .add ![.bvar 0, .func .one ![]]])))
      (.all ((rewrite v).q ▹ p))) = _
  rw [hb, hn]
  simp [inductionFormula, base, step, next, Rew.func]

open LeanTyping LeanTyping.Signature PropositionalRules ContextualLogic ExistentialRules
open EqualityRules Induction

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    (addOne : env.constants ``Nat.add_one = some ⟨0, addOneType⟩)
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)

include ordered A S introType elimType ndrec addOne recursor in
theorem proves_succInd {n : Nat} (v : Valuation n) (p : Semiproposition ℒₒᵣ 1) :
    Derives env (natContext n) (formula (close v (Arithmetic.succInd p))) := by
  rw [close_succInd]
  exact proves_axiom ordered A S introType elimType ndrec addOne recursor _

include ordered A S introType elimType ndrec addOne recursor in
/-- The exact, universally closed induction instance used by Foundation. -/
theorem proves_closed_induction (p : Semiproposition ℒₒᵣ 1) :
    Derives env [] (formula (Arithmetic.succInd p).univCl) :=
  UniversalClosure.of_uniform A _
    (fun v => proves_succInd ordered A S introType elimType ndrec addOne recursor v p)

include ordered A S introType elimType ndrec addOne recursor in
/-- Every instance of any restricted induction scheme follows from Nat.rec. -/
theorem proves_scheme (restriction : Semiproposition ℒₒᵣ 1 → Prop)
    (sentence : ArithmeticSentence) (h : sentence ∈ Arithmetic.InductionScheme ℒₒᵣ restriction) :
    Derives env [] (formula sentence) := by
  obtain ⟨p, _, rfl⟩ := h
  exact proves_closed_induction ordered A S introType elimType ndrec addOne recursor p

end VibeMath.Research.SourceInduction
