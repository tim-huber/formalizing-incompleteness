import Research.ConstructorPlanRenaming
import Research.FiniteInterfaceBinding

/-! Finite motive/recursor lookup and availability are invariant under name
permutations, including the interface bindings used for generated equations.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveRenaming

open ConstantRenaming RecursiveFieldParser FiniteConstructorPlans

/-- Rename every interface key and both stored expressions in first-match order. -/
def table (ρ : Lean.Name → Lean.Name) (t : Table) : Table :=
  t.map fun entry => (ρ entry.1, expr ρ entry.2.1, expr ρ entry.2.2)

variable (ρ : Equiv.Perm Lean.Name)

theorem lookup (t : Table) (n : Lean.Name) :
    FiniteConstructorPlans.lookup (table ρ t) (ρ n) =
      (FiniteConstructorPlans.lookup t n).map (fun p => (expr ρ p.1, expr ρ p.2)) := by
  induction t with
  | nil => rfl
  | cons entry t ih =>
    by_cases hn : n = entry.1
    · simp [table, FiniteConstructorPlans.lookup, hn]
    · simpa [table, FiniteConstructorPlans.lookup, hn] using ih

theorem motive (t : Table) : FiniteConstructorPlans.motive (table ρ t) = interface ρ (FiniteConstructorPlans.motive t) := by
  funext n
  have hl := lookup ρ t (ρ.symm n)
  simp only [Equiv.apply_symm_apply] at hl
  unfold FiniteConstructorPlans.motive interface
  dsimp only
  rw [hl]
  cases FiniteConstructorPlans.lookup t (ρ.symm n) <;> rfl

theorem recursor (t : Table) : FiniteConstructorPlans.recursor (table ρ t) = interface ρ (FiniteConstructorPlans.recursor t) := by
  funext n
  have hl := lookup ρ t (ρ.symm n)
  simp only [Equiv.apply_symm_apply] at hl
  unfold FiniteConstructorPlans.recursor interface
  dsimp only
  rw [hl]
  cases FiniteConstructorPlans.lookup t (ρ.symm n) <;> rfl

theorem available (t : Table) (ns : List Lean.Name) :
    FiniteConstructorPlans.available (table ρ t) (ns.map ρ) = FiniteConstructorPlans.available t ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons, FiniteConstructorPlans.available, lookup, Option.isSome_map, ih]

theorem bind_interfaces (t : Table) (n : Nat) (rs : Table) :
    bindInterfaces (table ρ t) n (table ρ rs) = table ρ (bindInterfaces t n rs) := by
  unfold bindInterfaces
  rw [recursor]
  simp only [table, List.map_map, Function.comp_def, interface, Equiv.symm_apply_apply, ConstantRenaming.liftN]

theorem finite_generate {t : Table} {ns : List Lean.Name} {fs : List Family} {target : Family}
    {B : VExpr} {p : DependentMinors.Plan} (h : FiniteConstructorPlans.generate t ns fs target B = some p) :
    FiniteConstructorPlans.generate (table ρ t) (ns.map ρ) (fs.map (family ρ)) (family ρ target)
      (expr ρ B) = some (plan ρ p) := by
  obtain ⟨hg, ha⟩ := FiniteConstructorPlans.generate_sound h
  have hac := (available_iff t _).mpr ha
  have hn : (family ρ target).name :: (fs.map (family ρ)).map Family.name =
      (target.name :: fs.map Family.name).map ρ := by
    simp only [family, List.map_cons, List.map_map, Function.comp_def]
  simp only [FiniteConstructorPlans.generate, hn, available, hac, ↓reduceIte, motive, recursor]
  exact generate ρ hg

end VibeMath.Research.RecursiveRenaming
