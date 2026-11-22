import Research.MutualMotiveTelescopes
import Research.FiniteConstructorPlans

/-! Actual motive-variable lookup in the complete generated mutual telescope. -/

open Lean4Lean

namespace VibeMath.Research.MutualRecursors

open DependentTelescope DependentArguments

theorem Family.motive_eq_lift (f : Family) (v : VLevel) (depth : Nat) :
    f.motive v depth = (motiveType f.indices f.expr v).liftN depth :=
  (motiveType_lift f.indices f.expr v depth 0).symm

theorem motives_append (v : VLevel) (first rest : List Family) (depth : Nat) :
    motives v (first ++ rest) depth = motives v first depth ++ motives v rest (depth + first.length) := by
  induction first generalizing depth <;> simp [motives, *, Nat.add_comm, Nat.add_left_comm]

/-- An arbitrary telescope field has its actual lifted type in the final context. -/
theorem telescope_lookup (Γ first rest : List VExpr) (A : VExpr) :
    Lookup (context Γ (first ++ A :: rest)) rest.length (A.liftN (rest.length + 1)) := by
  rw [context_append]
  simpa only [context, VExpr.lift, VExpr.liftN_liftN, liftVar_base, Nat.add_zero, Nat.add_comm] using
    Lookup.weakN (context_lift (A :: context Γ first) rest) (Lookup.zero (ty := A))

/-- The variable for each generated motive has the family's fully weakened indexed type. -/
theorem motive_lookup (Γ : List VExpr) (v : VLevel) (first rest : List Family) (f : Family) :
    Lookup (context Γ (motives v (first ++ f :: rest) 0)) rest.length
      (f.motive v (first ++ f :: rest).length) := by
  rw [motives_append, motives]
  have h := telescope_lookup Γ (motives v first 0) (motives v rest (first.length + 1))
    (f.motive v first.length)
  simp only [motives_length, Family.motive_eq_lift, VExpr.liftN_liftN,
    List.length_append, List.length_cons] at h ⊢
  simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Motive tables contain the actual bound variables; recursor slots are unused during header generation. -/
def motiveTable : List Family → FiniteConstructorPlans.Table
  | [] => []
  | f :: fs => (f.name, .bvar fs.length, .sort .zero) :: motiveTable fs

theorem motiveTable_lookup (first rest : List Family) (f : Family)
    (hn : f.name ∉ first.map Family.name) :
    FiniteConstructorPlans.lookup (motiveTable (first ++ f :: rest)) f.name =
      some (.bvar rest.length, .sort .zero) := by
  induction first with
  | nil => simp [motiveTable, FiniteConstructorPlans.lookup]
  | cons g first ih =>
    have hne : f.name ≠ g.name := by intro h; exact hn (by simp [h])
    simp only [List.cons_append, motiveTable, FiniteConstructorPlans.lookup, ite_eq_right hne]
    exact ih (fun h => hn (List.mem_cons_of_mem _ h))

/-- Every named family retrieves its own motive variable when family names are distinct. -/
theorem motiveTable_typed {env : VEnv} {U : Nat} (Γ : List VExpr) (v : VLevel)
    (fs : List Family) (hn : (fs.map Family.name).Nodup) {f : Family} (hf : f ∈ fs) :
    env.HasType U (context Γ (motives v fs 0)) (FiniteConstructorPlans.motive (motiveTable fs) f.name)
      (f.motive v fs.length) := by
  obtain ⟨first, rest, rfl⟩ := List.mem_iff_append.mp hf
  have hnot : f.name ∉ first.map Family.name := by
    have hd := (List.nodup_append.mp (by simpa only [List.map_append] using hn)).2.2
    intro h
    exact hd f.name h f.name (by simp) rfl
  rw [(FiniteConstructorPlans.projections (motiveTable_lookup first rest f hnot)).1]
  exact VEnv.HasType.bvar (motive_lookup Γ v first rest f)

/-- Form the indexed recursor result type from its actual typed motive. -/
theorem recursorType_typed {env : VEnv} {U : Nat} {Γ indices : List VExpr}
    {family motive : VExpr} {v : VLevel} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U))
    (hm : env.HasType U Γ motive (motiveType indices family v)) :
    env.IsType U Γ (recursorType indices family motive) := by
  have hinv := foralls_inversion henv (hm.isType henv hΓ)
  have ⟨u, hfamily⟩ := (hinv.2.forallE_inv henv).1
  apply foralls_typed hinv.1
  exact ⟨_, VEnv.HasType.forallE hfamily (BinderTyping.apply_fresh henv (applyFresh_typed henv hm))⟩

end VibeMath.Research.MutualRecursors
