import Research.EqualityRules

/-! Replace the recursor's successor with arithmetic addition by one. -/

open Lean4Lean

namespace VibeMath.Research.AdditionInduction

open LeanSyntax LeanTyping PropositionalRules ContextualLogic QuantifiedLogic
open PropositionalNegation InductionAxiom EqualityRules ImplicationTranslation
open Induction (zeroExpr succExpr natRecType)

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    (addOne : env.constants ``Nat.add_one = some ⟨0, addOneType⟩)
    {Γ : List VExpr} {p : VExpr}

/-- Substitute `n + 1` for the induction variable, inserting the binder needed by the addition-based
step. -/
def additionBody (p : VExpr) : VExpr :=
  (insert p).inst (binary ``Nat.add (.bvar 0) (.app succExpr zeroExpr))

include ordered A in
theorem addition_body_typed (hp : env.HasType 0 (natType :: Γ) p propType) :
    env.HasType 0 (natType :: Γ) (additionBody p) propType := by
  have h : env.IsDefEq 0 (natType :: Γ)
      (.app (.lam natType (insert p))
        (binary ``Nat.add (.bvar 0) (.app succExpr zeroExpr))) (additionBody p) propType :=
    .beta (body_weak ordered natType hp) (add_one_typed A (.bvar .zero))
  exact .trans (.symm h) h

include ordered A in
theorem successor_body_typed (hp : env.HasType 0 (natType :: Γ) p propType) :
    env.HasType 0 (natType :: Γ) (successorBody p) propType := by
  have h : env.IsDefEq 0 (natType :: Γ)
      (.app (.lam natType (insert p)) (.app succExpr (.bvar 0))) (successorBody p) propType :=
    .beta (body_weak ordered natType hp) (succ_typed A (.bvar .zero))
  exact .trans (.symm h) h

include ordered A ndrec addOne in
theorem addition_to_successor (hp : env.HasType 0 (natType :: Γ) p propType) :
    Derives env (natType :: Γ) (arrow (additionBody p) (successorBody p)) := by
  have hm : env.HasType 0 (natType :: Γ) (.lam natType (insert p))
      (.forallE natType propType) := .lamDF (A.nat_typed _) (body_weak ordered natType hp)
  have ha := add_one_typed A (show env.HasType 0 (natType :: Γ) (.bvar 0) natType from .bvar .zero)
  have hb := succ_typed A (show env.HasType 0 (natType :: Γ) (.bvar 0) natType from .bvar .zero)
  have h := transport_implication A ordered ndrec hm ha hb
    ⟨_, add_one addOne (.bvar .zero)⟩
  obtain ⟨proof, hproof⟩ := h
  exact ⟨proof, .defeqDF (arrow_congr ordered
    (.beta (body_weak ordered natType hp) ha)
    (.beta (body_weak ordered natType hp) hb)) hproof⟩

include ordered A ndrec addOne in
/-- Full internal induction with the arithmetic successor expression `n + 1`. -/
theorem addition_axiom
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    (hp : env.HasType 0 (natType :: Γ) p propType) :
    Derives env Γ (arrow (p.inst zeroExpr)
      (arrow (all (arrow p (additionBody p))) (all p))) := by
  have ha := addition_body_typed ordered A hp
  have hs := successor_body_typed ordered A hp
  have hstep := all_map ordered A (ClassicalRules.arrow_typed ordered hp ha)
    (arrow_map ordered hp ha hp (imp_refl hp)
      (addition_to_successor ordered A ndrec addOne hp))
  have hmap := arrow_map ordered
    (all_typed A (ClassicalRules.arrow_typed ordered hp hs)) (all_typed A hp)
    (all_typed A (ClassicalRules.arrow_typed ordered hp ha)) hstep (imp_refl (all_typed A hp))
  have hbaseEq : env.IsDefEq 0 Γ (.app (.lam natType p) zeroExpr)
      (p.inst zeroExpr) propType := .beta hp (zero_typed A)
  have hbase : env.HasType 0 Γ (p.inst zeroExpr) propType := .trans (.symm hbaseEq) hbaseEq
  exact (arrow_map ordered hbase
    (ClassicalRules.arrow_typed ordered
      (all_typed A (ClassicalRules.arrow_typed ordered hp hs)) (all_typed A hp))
    hbase (imp_refl hbase) hmap).imp_elim (predicate_axiom ordered A recursor hp)

end VibeMath.Research.AdditionInduction
