import Research.Substitution
import Research.LeanTyping

/-!
# Quantifier proof rules in the actual Lean4Lean judgment

The substitution theorem turns syntax translation into proof translation:
universal elimination is application, universal introduction is abstraction,
and eliminating an introduced universal proof reduces by Lean4Lean's beta rule.
These are statements about arbitrary arithmetic formulas and actual proof
terms, not assumptions that the target supports the desired inference rules.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.QuantifierRules

open LeanSyntax LeanTyping.Signature

variable {env : VEnv} {n : Nat}

theorem forall_elim (S : LeanTyping.Signature env)
    (p : Semisentence ℒₒᵣ (n + 1)) (t : Semiterm ℒₒᵣ Empty n)
    {proof : VExpr}
    (h : env.HasType 0 (natContext n) proof (formula (.all p))) :
    env.HasType 0 (natContext n) (.app proof (term t)) (formula (instantiate p t)) := by
  rw [formula_instantiate]
  exact .appDF h (S.term_typed t)

theorem forall_intro (S : LeanTyping.Signature env)
    (p : Semisentence ℒₒᵣ (n + 1)) {proof : VExpr}
    (h : env.HasType 0 (natContext (n + 1)) proof (formula p)) :
    env.HasType 0 (natContext n) (.lam natType proof) (formula (.all p)) :=
  .lamDF (S.nat_typed _) h

/-- A universal introduction followed by elimination computes to substitution
in the proof, at precisely the translation of the instantiated proposition. -/
theorem forall_beta (S : LeanTyping.Signature env)
    (p : Semisentence ℒₒᵣ (n + 1)) (t : Semiterm ℒₒᵣ Empty n)
    {proof : VExpr}
    (h : env.HasType 0 (natContext (n + 1)) proof (formula p)) :
    env.IsDefEq 0 (natContext n)
      (.app (.lam natType proof) (term t)) (proof.inst (term t))
      (formula (instantiate p t)) := by
  rw [formula_instantiate]
  exact .beta h (S.term_typed t)

#print axioms forall_elim
#print axioms forall_intro
#print axioms forall_beta

end VibeMath.Research.QuantifierRules
