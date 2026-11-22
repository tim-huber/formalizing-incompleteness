import Research.PropositionalNegation
import Research.QuantifiedLogic

/-!
# Negation across number quantifiers

A pointwise implication from `¬P` to `Q` suffices to derive both
`¬(∃ n, P n) → ∀ n, Q n` and `¬(∀ n, P n) → ∃ n, Q n`.
The second construction uses classical double-negation elimination. All proofs
are witnessed in the core typing relation, with arbitrary ambient parameters.
-/

open Lean4Lean

namespace VibeMath.Research.QuantifiedNegation

open LeanSyntax LeanTyping PropositionalRules ContextualLogic QuantifiedLogic
open PropositionalNegation ExistentialRules

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    {Γ : List VExpr} {p q : VExpr}

include ordered A introType in
theorem exists_negative (hp : env.HasType 0 (natType :: Γ) p propType)
    (hq : env.HasType 0 (natType :: Γ) q propType)
    (ih : Derives env (natType :: Γ) (arrow (notExpr p) q)) :
    Derives env Γ (arrow (notExpr (ex p)) (all q)) := by
  let c := notExpr (ex p)
  apply Derives.imp_intro (A.not_typed (ex_typed A hp))
  apply all_intro A
  have hp' := body_weak ordered c hp
  have hq' := body_weak ordered c hq
  have ih' : Derives env (natType :: c :: Γ) (arrow (notExpr (insert p)) (insert q)) := by
    simpa using derivation_weak ordered c ih
  have witness := witness_implication ordered A introType hp'
  have contra := contraposition ordered A hp'
    (type_weak ordered (ex_typed A hp')) witness
  have hn : Derives env (natType :: c :: Γ) (notExpr (ex (insert p)).lift) := by
    simpa [c] using (Derives.hyp (env := env) (Γ := Γ) (p := c)).weak ordered natType
  exact ih'.imp_elim (contra.imp_elim hn)

include ordered A S introType in
theorem all_negative (hp : env.HasType 0 (natType :: Γ) p propType)
    (hq : env.HasType 0 (natType :: Γ) q propType)
    (ih : Derives env (natType :: Γ) (arrow (notExpr p) q)) :
    Derives env Γ (arrow (notExpr (all p)) (ex q)) := by
  let c := notExpr (all p)
  let d := notExpr (ex (insert q))
  apply Derives.imp_intro (A.not_typed (all_typed A hp))
  have hp' := body_weak ordered c hp
  have hq' := body_weak ordered c hq
  apply Derives.dne ordered A S (ex_typed A hq')
  apply Derives.not_intro (A.not_typed (ex_typed A hq'))
  have hp'' := body_weak ordered d hp'
  have hq'' := body_weak ordered d hq'
  have ih'' : Derives env (natType :: d :: c :: Γ)
      (arrow (notExpr (insert (insert p))) (insert (insert q))) := by
    simpa using derivation_weak ordered d (derivation_weak ordered c ih)
  have hall : Derives env (d :: c :: Γ) (all (insert (insert p))) := by
    apply all_intro A
    apply Derives.dne ordered A S hp''
    have witness := witness_implication ordered A introType hq''
    have contra := contraposition ordered A hq''
      (type_weak ordered (ex_typed A hq'')) witness
    have hn : Derives env (natType :: d :: c :: Γ)
        (notExpr (ex (insert (insert q))).lift) := by
      simpa [d] using
        (Derives.hyp (env := env) (Γ := c :: Γ) (p := d)).weak ordered natType
    exact (contraposition ordered A (A.not_typed hp'') hq'' ih'').imp_elim
      (contra.imp_elim hn)
  have hnall : Derives env (d :: c :: Γ) (notExpr (all (insert (insert p)))) := by
    simpa [c] using (Derives.hyp (env := env) (Γ := Γ) (p := c)).weak ordered d
  exact hnall.not_elim hall

variable (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)

include ordered A elimType in
theorem all_refutes_exists (hp : env.HasType 0 (natType :: Γ) p propType)
    (hq : env.HasType 0 (natType :: Γ) q propType)
    (ih : Derives env (natType :: Γ) (arrow q (notExpr p))) :
    Derives env Γ (arrow (all q) (notExpr (ex p))) := by
  let c := all q
  let d := ex (insert p)
  apply Derives.imp_intro (all_typed A hq)
  simp only [lift_not, lift_ex]
  have hp' := body_weak ordered c hp
  have hq' := body_weak ordered c hq
  apply Derives.not_intro (ex_typed A hp')
  have hp'' := body_weak ordered d hp'
  have hq'' := body_weak ordered d hq'
  have ih'' : Derives env (natType :: d :: c :: Γ)
      (arrow (insert (insert q)) (notExpr (insert (insert p)))) := by
    simpa using derivation_weak ordered d (derivation_weak ordered c ih)
  have hmajor : Derives env (d :: c :: Γ) (ex (insert (insert p))) := Derives.hyp
  apply ex_elim ordered A elimType hp'' (A.false_typed _) hmajor
  apply all_intro A
  have hall : Derives env (natType :: d :: c :: Γ) (all (insert (insert q))).lift := by
    simpa [c] using
      ((Derives.hyp (env := env) (Γ := Γ) (p := c)).weak ordered d).weak ordered natType
  exact ih''.imp_elim (all_elim_fresh hall)

include ordered A elimType in
theorem exists_refutes_all (hp : env.HasType 0 (natType :: Γ) p propType)
    (hq : env.HasType 0 (natType :: Γ) q propType)
    (ih : Derives env (natType :: Γ) (arrow q (notExpr p))) :
    Derives env Γ (arrow (ex q) (notExpr (all p))) :=
  neg_swap ordered (ex_typed A hq) (all_typed A hp)
    (all_refutes_exists ordered A elimType hq hp (neg_swap ordered hp hq ih))

end VibeMath.Research.QuantifiedNegation
