import Research.ContextualLogic

/-! Classical propositional transformations, with core proof witnesses. -/

open Lean4Lean

namespace VibeMath.Research.PropositionalNegation

open LeanSyntax LeanTyping PropositionalRules ContextualLogic

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    {Γ : List VExpr} {p q r s : VExpr}

theorem imp_refl (hp : env.HasType 0 Γ p propType) :
    Derives env Γ (arrow p p) := .imp_intro hp .hyp

include ordered in
theorem imp_trans (hp : env.HasType 0 Γ p propType)
    (hpq : Derives env Γ (arrow p q)) (hqr : Derives env Γ (arrow q r)) :
    Derives env Γ (arrow p r) := by
  apply Derives.imp_intro hp
  have hpq' : Derives env (p :: Γ) (arrow p.lift q.lift) := by
    simpa using hpq.weak ordered p
  have hqr' : Derives env (p :: Γ) (arrow q.lift r.lift) := by
    simpa using hqr.weak ordered p
  exact hqr'.imp_elim (hpq'.imp_elim .hyp)

include ordered A in
theorem contraposition (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) (h : Derives env Γ (arrow p q)) :
    Derives env Γ (arrow (notExpr q) (notExpr p)) := by
  apply Derives.imp_intro (A.not_typed hq)
  simp only [lift_not]
  apply Derives.not_intro (type_weak ordered hp)
  have h' : Derives env (p.lift :: notExpr q :: Γ)
      (arrow p.lift.lift q.lift.lift) := by
    simpa using (h.weak ordered (notExpr q)).weak ordered p.lift
  have hnq : Derives env (p.lift :: notExpr q :: Γ) (notExpr q.lift.lift) := by
    simpa using (Derives.hyp (env := env) (Γ := Γ) (p := notExpr q)).weak ordered p.lift
  exact hnq.not_elim (h'.imp_elim .hyp)

include ordered A S in
theorem and_map (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (hr : env.HasType 0 Γ r propType) (hs : env.HasType 0 Γ s propType)
    (hpr : Derives env Γ (arrow p r)) (hqs : Derives env Γ (arrow q s)) :
    Derives env Γ (arrow (binary ``And p q) (binary ``And r s)) := by
  apply Derives.imp_intro (connective_typed A.and hp hq)
  simp only [lift_binary]
  have major : Derives env (binary ``And p q :: Γ) (binary ``And p.lift q.lift) :=
    Derives.hyp
  have hpr' : Derives env (binary ``And p q :: Γ) (arrow p.lift r.lift) := by
    simpa using hpr.weak ordered (binary ``And p q)
  have hqs' : Derives env (binary ``And p q :: Γ) (arrow q.lift s.lift) := by
    simpa using hqs.weak ordered (binary ``And p q)
  exact .and_intro S (type_weak ordered hr) (type_weak ordered hs)
    (hpr'.imp_elim (.and_left S (type_weak ordered hp) (type_weak ordered hq) major))
    (hqs'.imp_elim (.and_right S (type_weak ordered hp) (type_weak ordered hq) major))

include ordered A S in
theorem or_map (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (hr : env.HasType 0 Γ r propType) (hs : env.HasType 0 Γ s propType)
    (hpr : Derives env Γ (arrow p r)) (hqs : Derives env Γ (arrow q s)) :
    Derives env Γ (arrow (binary ``Or p q) (binary ``Or r s)) := by
  have left : Derives env Γ (arrow p (binary ``Or r s)) := by
    apply Derives.imp_intro hp
    have hpr' : Derives env (p :: Γ) (arrow p.lift r.lift) := by
      simpa using hpr.weak ordered p
    exact .or_left S (type_weak ordered hr) (type_weak ordered hs) (hpr'.imp_elim .hyp)
  have right : Derives env Γ (arrow q (binary ``Or r s)) := by
    apply Derives.imp_intro hq
    have hqs' : Derives env (q :: Γ) (arrow q.lift s.lift) := by
      simpa using hqs.weak ordered q
    exact .or_right S (type_weak ordered hr) (type_weak ordered hs) (hqs'.imp_elim .hyp)
  apply Derives.imp_intro (connective_typed A.or hp hq)
  have left' : Derives env (binary ``Or p q :: Γ)
      (arrow p.lift (binary ``Or r.lift s.lift)) := by
    simpa using left.weak ordered (binary ``Or p q)
  have right' : Derives env (binary ``Or p q :: Γ)
      (arrow q.lift (binary ``Or r.lift s.lift)) := by
    simpa using right.weak ordered (binary ``Or p q)
  exact .or_elim S (type_weak ordered hp) (type_weak ordered hq)
    (type_weak ordered (connective_typed A.or hr hs)) .hyp left' right'

include ordered A S in
theorem not_and_forward (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow (notExpr (binary ``And p q))
      (binary ``Or (notExpr p) (notExpr q))) := by
  let c := notExpr (binary ``And p q)
  apply Derives.imp_intro (A.not_typed (connective_typed A.and hp hq))
  have hp' : env.HasType 0 (c :: Γ) p.lift propType := type_weak ordered hp
  have hq' : env.HasType 0 (c :: Γ) q.lift propType := type_weak ordered hq
  have left : Derives env (c :: Γ)
      (arrow p.lift (binary ``Or (notExpr p.lift) (notExpr q.lift))) := by
    apply Derives.imp_intro hp'
    have hnq : Derives env (p.lift :: c :: Γ) (notExpr q.lift.lift) := by
      apply Derives.not_intro (type_weak ordered hq')
      have hnand : Derives env (q.lift.lift :: p.lift :: c :: Γ)
          (notExpr (binary ``And p.lift.lift.lift q.lift.lift.lift)) := by
        simpa [c] using
          ((Derives.hyp (env := env) (Γ := Γ) (p := c)).weak ordered p.lift).weak
            ordered q.lift.lift
      have hpp : Derives env (q.lift.lift :: p.lift :: c :: Γ) p.lift.lift.lift :=
        (Derives.hyp (env := env) (Γ := c :: Γ) (p := p.lift)).weak ordered q.lift.lift
      exact hnand.not_elim (.and_intro S
        (type_weak ordered (type_weak ordered hp'))
        (type_weak ordered (type_weak ordered hq')) hpp .hyp)
    exact .or_right S (A.not_typed (type_weak ordered hp'))
      (A.not_typed (type_weak ordered hq')) hnq
  have right : Derives env (c :: Γ)
      (arrow (notExpr p.lift) (binary ``Or (notExpr p.lift) (notExpr q.lift))) := by
    apply Derives.imp_intro (A.not_typed hp')
    exact .or_left S (A.not_typed (type_weak ordered hp'))
      (A.not_typed (type_weak ordered hq')) .hyp
  exact .or_elim S hp' (A.not_typed hp')
    (connective_typed A.or (A.not_typed hp') (A.not_typed hq')) (.em S hp') left right

include ordered A S in
theorem not_or_forward (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow (notExpr (binary ``Or p q))
      (binary ``And (notExpr p) (notExpr q))) := by
  let c := notExpr (binary ``Or p q)
  apply Derives.imp_intro (A.not_typed (connective_typed A.or hp hq))
  have hp' : env.HasType 0 (c :: Γ) p.lift propType := type_weak ordered hp
  have hq' : env.HasType 0 (c :: Γ) q.lift propType := type_weak ordered hq
  have hnp : Derives env (c :: Γ) (notExpr p.lift) := by
    apply Derives.not_intro hp'
    have hn : Derives env (p.lift :: c :: Γ)
        (notExpr (binary ``Or p.lift.lift q.lift.lift)) := by
      simpa [c] using (Derives.hyp (env := env) (Γ := Γ) (p := c)).weak ordered p.lift
    exact hn.not_elim (.or_left S (type_weak ordered hp') (type_weak ordered hq') .hyp)
  have hnq : Derives env (c :: Γ) (notExpr q.lift) := by
    apply Derives.not_intro hq'
    have hn : Derives env (q.lift :: c :: Γ)
        (notExpr (binary ``Or p.lift.lift q.lift.lift)) := by
      simpa [c] using (Derives.hyp (env := env) (Γ := Γ) (p := c)).weak ordered q.lift
    exact hn.not_elim (.or_right S (type_weak ordered hp') (type_weak ordered hq') .hyp)
  exact .and_intro S (A.not_typed hp') (A.not_typed hq') hnp hnq

include ordered A S in
theorem not_and_reverse (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow (binary ``Or (notExpr p) (notExpr q))
      (notExpr (binary ``And p q))) := by
  have hpq := connective_typed A.and hp hq
  have projp : Derives env Γ (arrow (binary ``And p q) p) := by
    apply Derives.imp_intro hpq
    exact .and_left S (type_weak ordered hp) (type_weak ordered hq) .hyp
  have projq : Derives env Γ (arrow (binary ``And p q) q) := by
    apply Derives.imp_intro hpq
    exact .and_right S (type_weak ordered hp) (type_weak ordered hq) .hyp
  have left := contraposition ordered A hpq hp projp
  have right := contraposition ordered A hpq hq projq
  let c := binary ``Or (notExpr p) (notExpr q)
  apply Derives.imp_intro (connective_typed A.or (A.not_typed hp) (A.not_typed hq))
  have left' : Derives env (c :: Γ)
      (arrow (notExpr p.lift) (notExpr (binary ``And p.lift q.lift))) := by
    simpa using left.weak ordered c
  have right' : Derives env (c :: Γ)
      (arrow (notExpr q.lift) (notExpr (binary ``And p.lift q.lift))) := by
    simpa using right.weak ordered c
  exact .or_elim S (A.not_typed (type_weak ordered hp))
    (A.not_typed (type_weak ordered hq)) (type_weak ordered (A.not_typed hpq))
    .hyp left' right'

include ordered A S in
theorem not_or_reverse (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) :
    Derives env Γ (arrow (binary ``And (notExpr p) (notExpr q))
      (notExpr (binary ``Or p q))) := by
  let c := binary ``And (notExpr p) (notExpr q)
  apply Derives.imp_intro (connective_typed A.and (A.not_typed hp) (A.not_typed hq))
  simp only [lift_not, lift_binary]
  have hp' : env.HasType 0 (c :: Γ) p.lift propType := type_weak ordered hp
  have hq' : env.HasType 0 (c :: Γ) q.lift propType := type_weak ordered hq
  have hnp : Derives env (c :: Γ) (notExpr p.lift) :=
    .and_left S (A.not_typed hp') (A.not_typed hq') .hyp
  have hnq : Derives env (c :: Γ) (notExpr q.lift) :=
    .and_right S (A.not_typed hp') (A.not_typed hq') .hyp
  apply Derives.not_intro (connective_typed A.or hp' hq')
  have left : Derives env (binary ``Or p.lift q.lift :: c :: Γ)
      (arrow p.lift.lift falseExpr) := by
    simpa using hnp.weak ordered (binary ``Or p.lift q.lift)
  have right : Derives env (binary ``Or p.lift q.lift :: c :: Γ)
      (arrow q.lift.lift falseExpr) := by
    simpa using hnq.weak ordered (binary ``Or p.lift q.lift)
  exact .or_elim S (type_weak ordered hp') (type_weak ordered hq') (A.false_typed _)
    .hyp left right

include ordered in
theorem neg_swap (hp : env.HasType 0 Γ p propType)
    (hq : env.HasType 0 Γ q propType) (h : Derives env Γ (arrow q (notExpr p))) :
    Derives env Γ (arrow p (notExpr q)) := by
  apply Derives.imp_intro hp
  simp only [lift_not]
  apply Derives.not_intro (type_weak ordered hq)
  have h' : Derives env (q.lift :: p :: Γ)
      (arrow q.lift.lift (notExpr p.lift.lift)) := by
    simpa using (h.weak ordered p).weak ordered q.lift
  exact (h'.imp_elim .hyp).not_elim
    ((Derives.hyp (env := env) (Γ := Γ) (p := p)).weak ordered q.lift)

end VibeMath.Research.PropositionalNegation
