import Research.PropositionalRules
import Lean4Lean.Theory.Typing.Lemmas

/-!
# Derived classical rules for translated arithmetic

Double-negation elimination is constructed from the checked propositional
rules. No double-negation rule is added as an axiom of the target relation.
This supplies the negative-atom case needed for general NNF negation translation.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.ClassicalRules

open LeanSyntax LeanTyping PropositionalRules

theorem arrow_typed {env : VEnv} (ordered : env.Ordered)
    {Γ : List VExpr} {p q : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType) :
    env.HasType 0 Γ (arrow p q) propType := by
  have hq' : env.HasType 0 (p :: Γ) q.lift propType := hq.weak ordered
  have h := VEnv.IsDefEq.forallEDF hp hq'
  have levels : env.IsDefEq 0 Γ (.sort (.imax .zero .zero)) propType
      (.sort (.succ (.imax .zero .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels h

theorem not_typed {env : VEnv} (ordered : env.Ordered) (S : LeanTyping.Signature env)
    {Γ : List VExpr} {p : VExpr} (hp : env.HasType 0 Γ p propType) :
    env.HasType 0 Γ (notExpr p) propType := arrow_typed ordered hp (S.false_typed Γ)

/-- Construct double-negation elimination by splitting on excluded middle and eliminating the
contradiction in the negative branch. -/
def doubleNegationTerm (p proof : VExpr) : VExpr :=
  .app (.app (.app (.app (app₂ ``Or.elim p (notExpr p)) p)
    (.app (.const ``Classical.em []) p))
    (.lam p (.bvar 0)))
    (.lam (notExpr p)
      (.app (.app (.const ``False.elim [.zero]) p.lift) (.app proof.lift (.bvar 0))))

theorem double_negation_elim {env : VEnv} (ordered : env.Ordered)
    (arithmetic : LeanTyping.Signature env) (logic : PropositionalRules.Signature env)
    {Γ : List VExpr} {p proof : VExpr}
    (hp : env.HasType 0 Γ p propType)
    (h : env.HasType 0 Γ proof (notExpr (notExpr p))) :
    env.HasType 0 Γ (doubleNegationTerm p proof) p := by
  have hnp := not_typed ordered arithmetic hp
  have hleft : env.HasType 0 Γ (.lam p (.bvar 0)) (arrow p p) :=
    .lamDF hp (.bvar .zero)
  have hp' : env.HasType 0 (notExpr p :: Γ) p.lift propType := hp.weak ordered
  have h' : env.HasType 0 (notExpr p :: Γ) proof.lift
      (arrow (notExpr p).lift falseExpr) := by
    simpa [VEnv.HasType, notExpr, arrow, falseExpr, VExpr.liftN] using
      h.weak (B := notExpr p) ordered
  have absurd : env.HasType 0 (notExpr p :: Γ) (.app proof.lift (.bvar 0)) falseExpr :=
    implication_elim h' (.bvar .zero)
  have hright : env.HasType 0 Γ
      (.lam (notExpr p)
        (.app (.app (.const ``False.elim [.zero]) p.lift) (.app proof.lift (.bvar 0))))
      (arrow (notExpr p) p) :=
    .lamDF hnp (logic.falsity_elim hp' absurd)
  exact logic.or_elim hp hnp hp (logic.excluded_middle hp) hleft hright

/-- The initial atomic sequent in Foundation's LK calculus has an actual
Lean4Lean proof: R(args) or its negative atom. -/
theorem atomic_identity {env : VEnv}
    (arithmetic : LeanTyping.Signature env) (logic : PropositionalRules.Signature env)
    {arity n : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) :
    env.HasType 0 (LeanTyping.Signature.natContext n)
      (.app (.const ``Classical.em []) (relation r args))
      (formula (.or (.rel r args) (.nrel r args))) :=
  logic.excluded_middle (arithmetic.relation_typed r args)

/-- Negating a negative atom in Foundation produces a positive atom.
Here is the corresponding classical proof transformation in the target. -/
theorem negative_atom_refutation {env : VEnv} (ordered : env.Ordered)
    (arithmetic : LeanTyping.Signature env) (logic : PropositionalRules.Signature env)
    {arity n : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) {proof : VExpr}
    (h : env.HasType 0 (LeanTyping.Signature.natContext n) proof
      (notExpr (formula (.nrel r args)))) :
    env.HasType 0 (LeanTyping.Signature.natContext n)
      (doubleNegationTerm (relation r args) proof) (formula (.rel r args)) :=
  double_negation_elim ordered arithmetic logic (arithmetic.relation_typed r args) h

#print axioms double_negation_elim
#print axioms atomic_identity
#print axioms negative_atom_refutation

end VibeMath.Research.ClassicalRules
