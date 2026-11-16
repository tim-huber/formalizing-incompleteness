import Research.ListLogic

/-! Core proof transformations used by the conjunction and cut rules of LK. -/

open Lean4Lean

namespace VibeMath.Research.SequentRules

open LeanSyntax LeanTyping PropositionalRules ContextualLogic PropositionalNegation

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    {Γ : List VExpr} {p q r : VExpr}

include ordered S in
theorem resolve (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (major : Derives env Γ (binary ``Or p q)) (hn : Derives env Γ (notExpr p)) :
    Derives env Γ q := by
  have left : Derives env Γ (arrow p q) := by
    apply Derives.imp_intro hp
    have hn' : Derives env (p :: Γ) (notExpr p.lift) := by
      simpa using hn.weak ordered p
    exact .absurd S (type_weak ordered hq) (hn'.not_elim .hyp)
  exact .or_elim S hp hq hq major left (imp_refl hq)

include ordered A S in
theorem conjunction (hr : env.HasType 0 Γ r propType)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (left : Derives env Γ (binary ``Or r p))
    (right : Derives env Γ (binary ``Or r q)) :
    Derives env Γ (binary ``Or r (binary ``And p q)) := by
  have hpq := connective_typed A.and hp hq
  have already := ListLogic.left_imp ordered S hr hpq
  have remaining : Derives env Γ (arrow (notExpr r) (binary ``Or r (binary ``And p q))) := by
    apply Derives.imp_intro (A.not_typed hr)
    have hr' := type_weak (extra := notExpr r) ordered hr
    have hp' := type_weak (extra := notExpr r) ordered hp
    have hq' := type_weak (extra := notExpr r) ordered hq
    have left' : Derives env (notExpr r :: Γ) (binary ``Or r.lift p.lift) := by
      simpa using left.weak ordered (notExpr r)
    have right' : Derives env (notExpr r :: Γ) (binary ``Or r.lift q.lift) := by
      simpa using right.weak ordered (notExpr r)
    exact .or_right S hr' (connective_typed A.and hp' hq')
      (.and_intro S hp' hq' (resolve ordered S hr' hp' left' .hyp)
        (resolve ordered S hr' hq' right' .hyp))
  exact .or_elim S hr (A.not_typed hr) (connective_typed A.or hr hpq)
    (.em S hr) already remaining

include ordered A S in
theorem cut (hr : env.HasType 0 Γ r propType)
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (incompatible : Derives env Γ (arrow q (notExpr p)))
    (left : Derives env Γ (binary ``Or r p))
    (right : Derives env Γ (binary ``Or r q)) : Derives env Γ r := by
  apply Derives.dne ordered A S hr
  apply Derives.not_intro (A.not_typed hr)
  have hr' := type_weak (extra := notExpr r) ordered hr
  have hp' := type_weak (extra := notExpr r) ordered hp
  have hq' := type_weak (extra := notExpr r) ordered hq
  have left' : Derives env (notExpr r :: Γ) (binary ``Or r.lift p.lift) := by
    simpa using left.weak ordered (notExpr r)
  have right' : Derives env (notExpr r :: Γ) (binary ``Or r.lift q.lift) := by
    simpa using right.weak ordered (notExpr r)
  have incompatible' : Derives env (notExpr r :: Γ) (arrow q.lift (notExpr p.lift)) := by
    simpa using incompatible.weak ordered (notExpr r)
  exact (incompatible'.imp_elim (resolve ordered S hr' hq' right' .hyp)).not_elim
    (resolve ordered S hr' hp' left' .hyp)

end VibeMath.Research.SequentRules
