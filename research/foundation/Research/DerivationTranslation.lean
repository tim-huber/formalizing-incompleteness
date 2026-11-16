import Research.SequentEncoding
import Research.QuantifiedSequentRules
import Research.NegationTranslation

/-!
# Translate every rule of Foundation's first-order sequent calculus

The source proof is Foundation's actual `LK.Derivation`. The conclusion is
existence of a core proof term, uniformly over finite number contexts and
valuations of the source's numbered free variables. No proof-preservation
assumption occurs among the hypotheses.
-/

open FFL FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.DerivationTranslation

open LeanSyntax LeanTyping LeanTyping.Signature PropositionalRules ContextualLogic
open PropositionalNegation SourceValuations SequentEncoding ExistentialRules

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)

include ordered A S introType elimType in
theorem derivation {Δ : LK.Sequent ℒₒᵣ} (d : LK.Derivation Δ) :
    ∀ n (v : Valuation n), Derives env (natContext n) (sequent v Δ) := by
  induction d with
  | identity r args =>
    intro n v
    have hp := A.formula_typed (close v (.rel r args))
    exact .or_elim S hp (A.not_typed hp) (typed A v _) (.em S hp)
      (member_imp ordered A S v (φ := .rel r args) (by simp))
      (member_imp ordered A S v (φ := .nrel r args) (by simp))
  | @cut Γ φ Δ _ _ ihp ihn =>
    intro n v
    have hp := A.formula_typed (close v φ)
    have hn := A.formula_typed (close v (∼φ))
    have hΓ := typed A v Γ
    have hΔ := typed A v Δ
    have hgoal := typed A v (Γ + Δ)
    have left := (to_pair ordered A S v φ).imp_elim (ihp n v)
    have right := (to_pair ordered A S v (∼φ)).imp_elim (ihn n v)
    have left' := (or_map ordered A S hΓ hp hgoal hp
      (weaken_imp ordered A S v (by intro ψ hψ; simp [hψ])) (imp_refl hp)).imp_elim left
    have right' := (or_map ordered A S hΔ hn hgoal hn
      (weaken_imp ordered A S v (by intro ψ hψ; simp [hψ])) (imp_refl hn)).imp_elim right
    have incompatible : Derives env (natContext n)
        (arrow (formula (close v (∼φ))) (notExpr (formula (close v φ)))) := by
      simpa using NegationTranslation.reverse_implication ordered A S elimType (close v φ)
    exact SequentRules.cut ordered A S hgoal hp hn incompatible left' right'
  | contraction _ ih =>
    intro n v
    exact (weaken_imp ordered A S v (by intro φ hφ; simpa using hφ)).imp_elim (ih n v)
  | weakening _ ih =>
    intro n v
    exact (weaken_imp ordered A S v (by intro φ hφ; simp [hφ])).imp_elim (ih n v)
  | verum =>
    intro n v
    exact (member_imp ordered A S v (φ := ⊤) (by simp)).imp_elim (.truth S)
  | @and Γ φ ψ _ _ ihp ihq =>
    intro n v
    have left := (to_pair ordered A S v φ).imp_elim (ihp n v)
    have right := (to_pair ordered A S v ψ).imp_elim (ihq n v)
    exact (of_pair ordered A S v (.and φ ψ)).imp_elim
      (SequentRules.conjunction ordered A S (typed A v Γ)
        (A.formula_typed (close v φ)) (A.formula_typed (close v ψ)) left right)
  | @or Γ φ ψ _ ih =>
    intro n v
    have hp := A.formula_typed (close v φ)
    have hq := A.formula_typed (close v ψ)
    have hΓ := typed A v Γ
    have hpq := connective_typed A.or hp hq
    have transform : Derives env (natContext n)
        (arrow (sequent v (Γ + ⦃φ, ψ⦄))
          (binary ``Or (sequent v Γ) (binary ``Or (formula (close v φ)) (formula (close v ψ))))) := by
      apply eliminate_imp ordered A S v (connective_typed A.or hΓ hpq)
      intro χ hχ
      simp only [Multiset.mem_add, Multiset.mem_atom_iff] at hχ
      rcases hχ with hχ | rfl | rfl
      · exact imp_trans ordered (A.formula_typed (close v χ))
          (member_imp ordered A S v hχ) (ListLogic.left_imp ordered S hΓ hpq)
      · exact imp_trans ordered hp (ListLogic.left_imp ordered S hp hq)
          (ListLogic.right_imp ordered S hΓ hpq)
      · exact imp_trans ordered hq (ListLogic.right_imp ordered S hp hq)
          (ListLogic.right_imp ordered S hΓ hpq)
    exact (of_pair ordered A S v (.or φ ψ)).imp_elim (transform.imp_elim (ih n v))
  | @all Γ φ _ ih =>
    intro n v
    let p := (rewrite v).q ▹ φ
    have hp := A.formula_typed p
    have shifted := (to_pair ordered A S (extend v) φ.free).imp_elim (ih (n + 1) (extend v))
    have shifted' : Derives env (natContext (n + 1))
        (binary ``Or (sequent (extend v) Γ⁺) (formula p)) := by
      simpa [p, close_free] using shifted
    have adjusted := (or_map ordered A S (typed A (extend v) Γ⁺) hp
      (type_weak ordered (typed A v Γ)) hp (shift_imp ordered A S v Γ)
      (imp_refl hp)).imp_elim shifted'
    exact (of_pair ordered A S v (.all φ)).imp_elim
      (QuantifiedSequentRules.universal env ordered A S (typed A v Γ) hp adjusted)
  | @exs Γ φ t _ ih =>
    intro n v
    let p := (rewrite v).q ▹ φ
    let witness := rewrite v t
    have hp := A.formula_typed p
    have hw := A.term_typed witness
    have hi : env.HasType 0 (natContext n) ((formula p).inst (term witness)) propType := by
      rw [← formula_instantiate]
      exact A.formula_typed (instantiate p witness)
    have introduction : Derives env (natContext n)
        (arrow (formula (close v (φ.subst ![t]))) (formula (close v (.exs φ)))) := by
      simpa [p, witness, translate_instance, close_exs, formula, QuantifiedLogic.ex,
        ExistentialRules.existsApp, natContext] using
        QuantifiedLogic.witness_general ordered A introType hp hw hi
    have major := (to_pair ordered A S v (φ.subst ![t])).imp_elim (ih n v)
    exact (of_pair ordered A S v (.exs φ)).imp_elim
      ((or_map ordered A S (typed A v Γ) (A.formula_typed (close v (φ.subst ![t])))
        (typed A v Γ) (A.formula_typed (close v (.exs φ)))
        (imp_refl (typed A v Γ)) introduction).imp_elim major)

open FFL.Entailment

include ordered A S introType elimType in
theorem theory_proof (T : ArithmeticTheory)
    (axioms : ∀ φ ∈ T, Derives env [] (formula φ)) (φ : ArithmeticSentence)
    (h : T ⊢ φ) : Derives env [] (formula φ) := by
  obtain ⟨proof⟩ := h
  have translated := derivation ordered A S introType elimType proof.derivation 0 closedValuation
  apply (eliminate_imp ordered A S closedValuation (A.sentence_typed φ) ?_).imp_elim translated
  intro ψ hψ
  change ψ ∈ (⦃φ⦄ + ∼proof.axioms).map Rewriting.emb at hψ
  obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.mp hψ
  rw [close_sentence]
  simp only [Multiset.mem_add, Multiset.mem_atom_iff, Multiset.mem_tilde_iff] at hχ
  rcases hχ with rfl | hχ
  · exact imp_refl (A.sentence_typed _)
  have axiomProof := axioms (∼χ) (proof.axioms_mem (∼χ) hχ)
  have incompatible : Derives env [] (arrow (formula χ) (notExpr (formula (∼χ)))) := by
    simpa [natContext] using NegationTranslation.reverse_implication ordered A S elimType (∼χ)
  apply Derives.imp_intro (A.sentence_typed χ)
  have incompatible' : Derives env [formula χ]
      (arrow (formula χ).lift (notExpr (formula (∼χ)).lift)) := by
    simpa using incompatible.weak ordered (formula χ)
  exact .absurd S (type_weak ordered (A.sentence_typed φ))
    ((incompatible'.imp_elim .hyp).not_elim (axiomProof.weak ordered (formula χ)))

#print axioms derivation
#print axioms theory_proof

end VibeMath.Research.DerivationTranslation
