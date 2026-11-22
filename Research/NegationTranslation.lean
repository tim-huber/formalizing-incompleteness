import Research.QuantifiedNegation

/-!
# Translating classical negation normal form

For every arithmetic formula, a core proof of its native negation gives a core
proof of the translation of its Foundation negation. This is a structural
theorem covering all formulas and all numbers of external number parameters.
The assumptions are completed core environment ordering and finite constant
lookups; compatibility of negation is proved, rather than assumed.
-/

open FFL FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.NegationTranslation

open LeanSyntax LeanTyping PropositionalRules ContextualLogic PropositionalNegation
open LeanTyping.Signature ExistentialRules

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)

include ordered A S introType in
theorem negation_implication {n : Nat} (φ : Semisentence ℒₒᵣ n) :
    Derives env (natContext n) (arrow (notExpr (formula φ)) (formula (∼φ))) := by
  induction φ with
  | verum =>
    apply Derives.imp_intro (A.not_typed (A.formula_typed (.verum : Semisentence ℒₒᵣ _)))
    exact (Derives.hyp (p := notExpr trueExpr)).not_elim (.truth S)
  | falsum =>
    apply Derives.imp_intro (A.not_typed (A.false_typed _))
    exact .truth S
  | rel r args => exact imp_refl (A.not_typed (A.relation_typed r args))
  | nrel r args =>
    apply Derives.imp_intro (A.not_typed (A.not_typed (A.relation_typed r args)))
    exact .dne ordered A S (type_weak ordered (A.relation_typed r args)) .hyp
  | and p q ihp ihq =>
    exact imp_trans ordered
      (A.not_typed (A.formula_typed (.and p q)))
      (not_and_forward ordered A S (A.formula_typed p) (A.formula_typed q))
      (or_map ordered A S (A.not_typed (A.formula_typed p))
        (A.not_typed (A.formula_typed q)) (A.formula_typed (∼p)) (A.formula_typed (∼q))
        ihp ihq)
  | or p q ihp ihq =>
    exact imp_trans ordered
      (A.not_typed (A.formula_typed (.or p q)))
      (not_or_forward ordered A S (A.formula_typed p) (A.formula_typed q))
      (and_map ordered A S (A.not_typed (A.formula_typed p))
        (A.not_typed (A.formula_typed q)) (A.formula_typed (∼p)) (A.formula_typed (∼q))
        ihp ihq)
  | all p ih =>
    exact QuantifiedNegation.all_negative ordered A S introType
      (A.formula_typed p) (A.formula_typed (∼p)) ih
  | exs p ih =>
    exact QuantifiedNegation.exists_negative ordered A introType
      (A.formula_typed p) (A.formula_typed (∼p)) ih

include ordered A S introType in
theorem negation_compatible {n : Nat} (φ : Semisentence ℒₒᵣ n)
    (h : Derives env (natContext n) (notExpr (formula φ))) :
    Derives env (natContext n) (formula (∼φ)) :=
  (negation_implication ordered A S introType φ).imp_elim h

variable (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)

include ordered A S elimType in
theorem reverse_implication {n : Nat} (φ : Semisentence ℒₒᵣ n) :
    Derives env (natContext n) (arrow (formula (∼φ)) (notExpr (formula φ))) := by
  induction φ with
  | verum =>
    apply Derives.imp_intro (A.false_typed _)
    exact .absurd S (type_weak ordered
      (A.not_typed (A.formula_typed (.verum : Semisentence ℒₒᵣ _)))) .hyp
  | falsum =>
    apply Derives.imp_intro (A.formula_typed (.verum : Semisentence ℒₒᵣ _))
    apply Derives.not_intro (A.false_typed _)
    exact .hyp
  | rel r args => exact imp_refl (A.not_typed (A.relation_typed r args))
  | nrel r args =>
    exact neg_swap ordered (A.relation_typed r args) (A.not_typed (A.relation_typed r args))
      (imp_refl (A.not_typed (A.relation_typed r args)))
  | and p q ihp ihq =>
    exact imp_trans ordered (A.formula_typed (∼(.and p q)))
      (or_map ordered A S (A.formula_typed (∼p)) (A.formula_typed (∼q))
        (A.not_typed (A.formula_typed p)) (A.not_typed (A.formula_typed q)) ihp ihq)
      (not_and_reverse ordered A S (A.formula_typed p) (A.formula_typed q))
  | or p q ihp ihq =>
    exact imp_trans ordered (A.formula_typed (∼(.or p q)))
      (and_map ordered A S (A.formula_typed (∼p)) (A.formula_typed (∼q))
        (A.not_typed (A.formula_typed p)) (A.not_typed (A.formula_typed q)) ihp ihq)
      (not_or_reverse ordered A S (A.formula_typed p) (A.formula_typed q))
  | all p ih =>
    exact QuantifiedNegation.exists_refutes_all ordered A elimType
      (A.formula_typed p) (A.formula_typed (∼p)) ih
  | exs p ih =>
    exact QuantifiedNegation.all_refutes_exists ordered A elimType
      (A.formula_typed p) (A.formula_typed (∼p)) ih

include ordered A S introType elimType in
theorem negation_iff {n : Nat} (φ : Semisentence ℒₒᵣ n) :
    Derives env (natContext n) (formula (∼φ)) ↔
      Derives env (natContext n) (notExpr (formula φ)) :=
  ⟨fun h => (reverse_implication ordered A S elimType φ).imp_elim h,
    negation_compatible ordered A S introType φ⟩

include ordered A S elimType in
theorem contradiction {n : Nat} (φ : Semisentence ℒₒᵣ n)
    (hp : Derives env (natContext n) (formula φ))
    (hn : Derives env (natContext n) (formula (∼φ))) :
    Derives env (natContext n) falseExpr :=
  ((reverse_implication ordered A S elimType φ).imp_elim hn).not_elim hp

#print axioms negation_implication
#print axioms negation_compatible
#print axioms reverse_implication
#print axioms negation_iff

end VibeMath.Research.NegationTranslation
