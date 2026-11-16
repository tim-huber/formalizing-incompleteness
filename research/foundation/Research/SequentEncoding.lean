import Research.ListLogic
import Research.SourceValuations
import Foundation.FirstOrder.LK.Basic

/-! Finite source sequents as core disjunctions, with checked structural rules. -/

open FFL FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.SequentEncoding

open LeanSyntax LeanTyping LeanTyping.Signature PropositionalRules ContextualLogic
open SourceValuations

/-- Translate the finitely many sequent formulas after applying the source valuation; the list order
comes from `Finset.toList`. -/
noncomputable def entries {n : Nat} (v : Valuation n) (Δ : LK.Sequent ℒₒᵣ) : List VExpr :=
  Δ.toList.map (fun φ => formula (close v φ))

/-- Represent a one-sided sequent by the disjunction of its translated, valuation-instantiated
formulas. -/
noncomputable def sequent {n : Nat} (v : Valuation n) (Δ : LK.Sequent ℒₒᵣ) : VExpr :=
  ListLogic.disjunction (entries v Δ)

theorem entries_mem {n : Nat} (v : Valuation n) (Δ : LK.Sequent ℒₒᵣ) (e : VExpr) :
    e ∈ entries v Δ ↔ ∃ φ ∈ Δ, formula (close v φ) = e := by
  simp [entries]

variable {env : VEnv} (ordered : env.Ordered)
    (A : LeanTyping.Signature env) (S : PropositionalRules.Signature env)
    {n : Nat} (v : Valuation n) {Δ Θ : LK.Sequent ℒₒᵣ}

include A in
theorem entries_typed (Δ : LK.Sequent ℒₒᵣ) :
    ∀ p ∈ entries v Δ, env.HasType 0 (natContext n) p propType := by
  intro p hp
  obtain ⟨φ, _, rfl⟩ := (entries_mem v Δ p).mp hp
  exact A.formula_typed (close v φ)

include A in
theorem typed (Δ : LK.Sequent ℒₒᵣ) :
    env.HasType 0 (natContext n) (sequent v Δ) propType :=
  ListLogic.typed A _ (entries_typed A v Δ)

include ordered A S in
theorem member_imp {φ : Proposition ℒₒᵣ} (h : φ ∈ Δ) :
    Derives env (natContext n) (arrow (formula (close v φ)) (sequent v Δ)) :=
  ListLogic.member_imp ordered A S _ (entries_typed A v Δ)
    ((entries_mem v Δ _).mpr ⟨φ, h, rfl⟩)

include ordered A S in
theorem eliminate_imp {r : VExpr} (hr : env.HasType 0 (natContext n) r propType)
    (h : ∀ φ ∈ Δ, Derives env (natContext n) (arrow (formula (close v φ)) r)) :
    Derives env (natContext n) (arrow (sequent v Δ) r) := by
  apply ListLogic.eliminate_imp ordered A S _ (entries_typed A v Δ) hr
  intro p hp
  obtain ⟨φ, hφ, rfl⟩ := (entries_mem v Δ p).mp hp
  exact h φ hφ

include ordered A S in
theorem weaken_imp (h : Δ ⊆ Θ) :
    Derives env (natContext n) (arrow (sequent v Δ) (sequent v Θ)) :=
  eliminate_imp ordered A S v (typed A v Θ) (fun _ hφ => member_imp ordered A S v (h hφ))

include ordered A S in
theorem to_pair (φ : Proposition ℒₒᵣ) :
    Derives env (natContext n) (arrow (sequent v (Δ + ⦃φ⦄))
      (binary ``Or (sequent v Δ) (formula (close v φ)))) := by
  have hp := A.formula_typed (close v φ)
  have hΔ := typed A v Δ
  apply eliminate_imp ordered A S v (connective_typed A.or hΔ hp)
  intro ψ hψ
  simp only [Multiset.mem_add, Multiset.mem_atom_iff] at hψ
  rcases hψ with hψ | rfl
  · exact PropositionalNegation.imp_trans ordered (A.formula_typed (close v ψ))
      (member_imp ordered A S v hψ) (ListLogic.left_imp ordered S hΔ hp)
  · exact ListLogic.right_imp ordered S hΔ hp

include ordered A S in
theorem of_pair (φ : Proposition ℒₒᵣ) :
    Derives env (natContext n) (arrow
      (binary ``Or (sequent v Δ) (formula (close v φ))) (sequent v (Δ + ⦃φ⦄))) := by
  have hp := A.formula_typed (close v φ)
  have hΔ := typed A v Δ
  exact ListLogic.or_cases_imp ordered S hΔ hp (typed A v _) (connective_typed A.or hΔ hp)
    (weaken_imp ordered A S v (by intro ψ hψ; simp [hψ]))
    (member_imp ordered A S v (by simp))

include ordered A S in
theorem singleton_elim (φ : Proposition ℒₒᵣ)
    (h : Derives env (natContext n) (sequent v ⦃φ⦄)) :
    Derives env (natContext n) (formula (close v φ)) := by
  apply (eliminate_imp ordered A S v (A.formula_typed (close v φ)) ?_).imp_elim h
  intro ψ hψ
  have : ψ = φ := by simpa using hψ
  subst ψ
  exact PropositionalNegation.imp_refl (A.formula_typed (close v φ))

include ordered A S in
theorem shift_imp (Δ : LK.Sequent ℒₒᵣ) :
    Derives env (natContext (n + 1))
      (arrow (sequent (extend v) Δ⁺) (sequent v Δ).lift) := by
  have targetTyped : ∀ e ∈ (entries v Δ).map VExpr.lift,
      env.HasType 0 (natContext (n + 1)) e propType := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact type_weak ordered (entries_typed A v Δ p hp)
  have h := ListLogic.map_imp ordered A S (entries (extend v) Δ⁺)
    ((entries v Δ).map VExpr.lift) (entries_typed A (extend v) Δ⁺) targetTyped ?_
  · simpa [sequent] using h
  intro e he
  obtain ⟨φ, hφ, rfl⟩ := (entries_mem (extend v) Δ⁺ e).mp he
  change φ ∈ Δ.map Rewriting.shift at hφ
  obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hφ
  exact List.mem_map.mpr ⟨formula (close v ψ), (entries_mem v Δ _).mpr ⟨ψ, hψ, rfl⟩,
    by simp [close_shift, formula_bShift]⟩

end VibeMath.Research.SequentEncoding
