import Research.SequentRules
import Research.QuantifiedLogic

/-! Move universal quantification past a disjunct independent of its variable. -/

open Lean4Lean

namespace VibeMath.Research.QuantifiedSequentRules

open LeanSyntax LeanTyping PropositionalRules ContextualLogic QuantifiedLogic

theorem universal (env : VEnv) (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    {Γ : List VExpr} {r p : VExpr}
    (hr : env.HasType 0 Γ r propType)
    (hp : env.HasType 0 (natType :: Γ) p propType)
    (h : Derives env (natType :: Γ) (binary ``Or r.lift p)) :
    Derives env Γ (binary ``Or r (all p)) := by
  have hap := all_typed A hp
  have already := ListLogic.left_imp ordered S hr hap
  have remaining : Derives env Γ (arrow (notExpr r) (binary ``Or r (all p))) := by
    apply Derives.imp_intro (A.not_typed hr)
    have hp' := body_weak ordered (notExpr r) hp
    have result : Derives env (notExpr r :: Γ) (all (insert p)) := by
      apply all_intro A
      have h' : Derives env (natType :: notExpr r :: Γ)
          (binary ``Or r.lift.lift (insert p)) := by
        simpa using derivation_weak ordered (notExpr r) h
      have hn : Derives env (natType :: notExpr r :: Γ) (notExpr r.lift.lift) := by
        simpa using
          (Derives.hyp (env := env) (Γ := Γ) (p := notExpr r)).weak ordered natType
      exact SequentRules.resolve ordered S
        (type_weak ordered (type_weak ordered hr)) hp' h' hn
    exact .or_right S (type_weak ordered hr) (all_typed A hp') result
  exact .or_elim S hr (A.not_typed hr) (connective_typed A.or hr hap)
    (.em S hr) already remaining

end VibeMath.Research.QuantifiedSequentRules
