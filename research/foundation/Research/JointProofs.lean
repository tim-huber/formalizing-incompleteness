import Research.HistoryAmalgamation
import Research.ExtensionArithmetic

/-! Any finite family of supported, separately proved statements can be proved
in one common completed safe extension of the starting environment. -/

open Lean4Lean

namespace VibeMath.Research.JointProofs

/-- The statement mentions only names in the fixed initial interface. -/
def Supported (objects : List VObject) (p : VExpr) : Prop :=
  ∀ n ∈ ConstantRenaming.names p, n ∈ FiniteRenaming.support objects

theorem finite_family (objects : List VObject) (ready : HistoryAmalgamation.Ready objects)
    {α : Type*} (statements : α → VExpr) (xs : Finset α)
    (hs : ∀ x ∈ xs, Supported objects (statements x))
    (hp : ∀ x ∈ xs, ExtensionArithmetic.Provable (FiniteCertificates.environment objects) (statements x)) :
    ∃ ds env', SafeAdmission.History (FiniteCertificates.environment objects) ds env' ∧
      ∀ x ∈ xs, LeanTarget.Provable env' (statements x) := by
  classical
  induction xs using Finset.induction_on with
  | empty => exact ⟨[], _, .nil, by simp⟩
  | @insert x xs hx ih =>
    obtain ⟨ds, env', hh, hxs⟩ := ih
      (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      (fun x hx => hp x (Finset.mem_insert_of_mem hx))
    obtain ⟨xds, xenv, xhist, xp, hxp⟩ := hp x (Finset.mem_insert_self _ _)
    obtain ⟨ρ, merged, mergedDs, _, hfix, hhist, hleft, hright⟩ :=
      HistoryAmalgamation.amalgamate objects ready hh xhist
    refine ⟨mergedDs, merged, hhist, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have hty := ConstantRenaming.typing ρ hright hxp
      have he := ConstantRenaming.expr_fixed ρ (statements y)
        (fun n hn => hfix n (hs y (Finset.mem_insert_self _ _) n hn))
      exact ⟨ConstantRenaming.expr ρ xp, by simpa only [he, List.map_nil] using hty⟩
    · obtain ⟨proof, ht⟩ := hxs y hy
      exact ⟨proof, ht.mono hleft⟩

end VibeMath.Research.JointProofs
