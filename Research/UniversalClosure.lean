import Research.SourceValuations
import Research.QuantifiedLogic

/-!
Close a uniformly proved open formula by Foundation's actual universal-closure
operation. The proof quantifies its finite free-variable support; it works for
any formula, not just induction instances.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Rewriting Lean4Lean

namespace VibeMath.Research.UniversalClosure

open LeanSyntax LeanTyping LeanTyping.Signature ContextualLogic QuantifiedLogic
open SourceValuations

theorem closure_eq_iterated {ξ : Type} {k : Nat} (p : Semiformula ℒₒᵣ ξ (0 + k)) :
    (∀¹* p) = ∀¹^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (.all p)

variable {env : VEnv} (A : LeanTyping.Signature env)

include A in
theorem all_iterated {n k : Nat} (p : Semisentence ℒₒᵣ (n + k))
    (h : Derives env (natContext (n + k)) (formula p)) :
    Derives env (natContext n) (formula (∀¹^[k] p)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [allItr_succ]
    exact ih (.all p) (all_intro A h)

include A in
/-- Uniform derivability under finite number valuations proves the universal closure. -/
theorem of_uniform (p : Proposition ℒₒᵣ)
    (h : ∀ {n : Nat} (v : Valuation n), Derives env (natContext n) (formula (close v p))) :
    Derives env [] (formula p.univCl) := by
  let k := p.fvSup
  let ω : Rew ℒₒᵣ Nat 0 Empty (0 + k) :=
    ((rewrite closedValuation).qpow k).comp (Rew.fixitr 0 k)
  let v : Valuation (0 + k) := fun i => ω (.fvar i)
  have hω : ω = rewrite v := by
    ext i
    · exact Fin.elim0 i
    · rfl
  have hclosed : close closedValuation p.univCl' = ∀¹^[k] (close v p) := by
    rw [close, Semiformula.univCl', closure_eq_iterated]
    rw [Rewriting.smul_allItr, ← TransitiveRewriting.comp_app]
    change ∀¹^[k] (ω ▹ p) = _
    rw [hω]
    rfl
  have hsentence : close closedValuation p.univCl' = p.univCl := by
    rw [← Semiformula.coe_univCl_eq_univCl']
    exact close_sentence closedValuation p.univCl
  rw [← hsentence, hclosed]
  exact all_iterated A _ (h v)

end VibeMath.Research.UniversalClosure
