import Research.RecursiveTermRenaming

/-! Successful complete constructor-plan generation commutes with global renaming.
Field positions, recursive-call order, and dependent output indices are retained.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveRenaming

open ConstantRenaming RecursiveFieldParser RecursiveFieldSelection DependentConstructorPlans

/-- Transport a name-indexed expression interface along a name permutation. -/
def interface (ρ : Equiv.Perm Lean.Name) (f : Lean.Name → VExpr) (n : Lean.Name) : VExpr :=
  expr ρ (f (ρ.symm n))

variable (ρ : Equiv.Perm Lean.Name)

theorem under_field (f : Family) : family ρ (underField f) = underField (family ρ f) := by
  simp only [family, underField, List.map_map, Function.comp_def, VExpr.lift, ConstantRenaming.liftN]

theorem fields {ns : List Lean.Name} {fs : List Family} {ds : List VExpr} {rs : List (Option Selected)}
    (h : DependentConstructorPlans.fields ns fs ds = some rs) :
    DependentConstructorPlans.fields (ns.map ρ) (fs.map (family ρ)) (ds.map (expr ρ)) =
      some (rs.map (Option.map (selected ρ))) := by
  induction ds generalizing fs rs with
  | nil => cases h; rfl
  | cons A ds ih =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, ht, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hf : (fs.map (family ρ)).map underField = (fs.map underField).map (family ρ) := by
      simp only [List.map_map, Function.comp_def, under_field]
    simp only [List.map_cons, DependentConstructorPlans.fields, classify, hr, Option.map_some,
      Option.bind_eq_bind, Option.bind_some, hf, ih ht, Option.pure_def]

theorem make_call (m r : Lean.Name → VExpr) (total remaining : Nat) (s : Selected) :
    makeCall (interface ρ m) (interface ρ r) total remaining (selected ρ s) =
      call ρ (makeCall m r total remaining s) := by
  simp only [makeCall, selected, family, interface, Equiv.symm_apply_apply, call,
    argument_lift, ConstantRenaming.liftN, family_expr, expr]

theorem calls (m r : Lean.Name → VExpr) (total : Nat) (rs : List (Option Selected)) :
    DependentConstructorPlans.calls (interface ρ m) (interface ρ r) total
      (rs.map (Option.map (selected ρ))) = (DependentConstructorPlans.calls m r total rs).map (call ρ) := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    cases s <;> simp only [List.map_cons, Option.map_none, Option.map_some,
      DependentConstructorPlans.calls, List.length_map, make_call, ih, List.map_cons]

/-- The generated plan is exactly the renamed original plan, including all recursive calls. -/
theorem generate {ns : List Lean.Name} {fs : List Family} {target : Family}
    {m r : Lean.Name → VExpr} {B : VExpr} {p : DependentMinors.Plan}
    (h : DependentConstructorPlans.generate ns fs target m r B = some p) :
    DependentConstructorPlans.generate (ns.map ρ) (fs.map (family ρ)) (family ρ target)
      (interface ρ m) (interface ρ r) (expr ρ B) = some (plan ρ p) := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hm
  obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hs := fields ρ hrs
  simp only [DependentConstructorPlans.generate, parse_view, hv, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, matches_family, hm, ↓reduceIte,
    extract_argument]
  simp only [view, hs, Option.bind_some, calls, List.length_map, Option.pure_def, plan, argument]

end VibeMath.Research.RecursiveRenaming
