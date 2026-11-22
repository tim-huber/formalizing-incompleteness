import Research.MutualMotiveLookups
import Research.DependentBodyComputability

/-! Expose the actual binder telescope of generated minor premises.
All minor types start in the common parameter-and-motive context. Each is
weakened beneath its predecessors, preserving the type of every bound branch.
-/

open Lean4Lean

namespace VibeMath.Research.MinorTelescopes

open DependentTelescope DependentMinors DependentComputability

/-- Turn minor types in one common context into declaration-order binder domains. -/
def domains : List VExpr → Nat → List VExpr
  | [], _ => []
  | A :: types, depth => A.liftN depth :: domains types (depth + 1)

theorem domains_length (types : List VExpr) (depth : Nat) : (domains types depth).length = types.length := by
  induction types generalizing depth <;> simp [domains, *]

theorem domains_append (first rest : List VExpr) (depth : Nat) :
    domains (first ++ rest) depth = domains first depth ++ domains rest (depth + first.length) := by
  induction first generalizing depth <;> simp [domains, *, Nat.add_comm, Nat.add_left_comm]

/-- The compact minor binder construction equals its literal dependent telescope. -/
theorem foralls_domains (types : List VExpr) (result : VExpr) (depth : Nat) :
    foralls (domains types depth) (result.liftN (depth + types.length)) =
      (hypotheses types result).liftN depth := by
  induction types generalizing depth with
  | nil => simp [domains, foralls, hypotheses]
  | cons A types ih =>
    simp only [domains, foralls, hypotheses, VExpr.liftN, List.length_cons]
    rw [show depth + (types.length + 1) = (depth + 1) + types.length by omega, ih]
    exact congrArg (VExpr.forallE (A.liftN depth)) (VExpr.liftN'_liftN_lo _ depth 1).symm

theorem hypotheses_eq_foralls (types : List VExpr) (result : VExpr) :
    hypotheses types result = foralls (domains types 0) (result.liftN types.length) := by
  simpa only [Nat.zero_add, VExpr.liftN_zero] using (foralls_domains types result 0).symm

/-- Independent minor types remain well-formed as the earlier minor variables are bound. -/
theorem domains_typed_from {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (types : List VExpr) (ht : ∀ A ∈ types, env.IsType U Γ A)
    (Γ' : List VExpr) (depth : Nat) (W : Ctx.LiftN depth 0 Γ Γ') :
    WellFormed env U Γ' (domains types depth) := by
  induction types generalizing Γ' depth with
  | nil => trivial
  | cons A types ih =>
    obtain ⟨u, hA⟩ := ht A (List.mem_cons_self ..)
    refine ⟨⟨u, hA.weakN henv W⟩, ?_⟩
    exact ih (fun B hB => ht B (List.mem_cons_of_mem _ hB)) _ (depth + 1)
      (Ctx.LiftN.comp (Nat.le_refl 0) (Nat.zero_le depth) W .one)

theorem domains_wellFormed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (types : List VExpr) (ht : ∀ A ∈ types, env.IsType U Γ A) :
    WellFormed env U Γ (domains types 0) := domains_typed_from henv types ht Γ 0 (.zero [])

/-- Every bound minor variable has its original generated minor type, lifted under all minors. -/
theorem branch_lookup (Γ first rest : List VExpr) (A : VExpr) :
    Lookup (context Γ (domains (first ++ A :: rest) 0)) rest.length
      (A.liftN (first ++ A :: rest).length) := by
  rw [domains_append, domains]
  have h := MutualRecursors.telescope_lookup Γ (domains first 0) (domains rest (first.length + 1))
    (A.liftN first.length)
  simp only [domains_length, VExpr.liftN_liftN, List.length_append, List.length_cons] at h ⊢
  simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- The complete literal minor telescope is generated primitive recursively. -/
theorem domains_primrec : Primrec₂ domains := by
  have h := ListStateRecursion.run_primrec (fun (n : Nat) (_ : VExpr) => n + 1)
    (fun _ => ([] : List VExpr)) (fun n A rest => A.liftN n :: rest)
    (by primrec) (Primrec.const []) (by primrec)
  apply h.of_eq
  intro types depth
  induction types generalizing depth <;> simp only [ListStateRecursion.run, domains, *]

end VibeMath.Research.MinorTelescopes
