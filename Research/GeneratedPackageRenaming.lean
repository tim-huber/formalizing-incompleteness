import Research.GeneratedPackage
import Research.EnvironmentRenaming

/-! Generated packages commute with permutations when every reserved name and
all references in their headers and equations are transported together. A schema
with derived names must separately show that its generator respects the permutation. -/

open Lean4Lean

namespace VibeMath.Research.GeneratedPackage

/-- Rename every reserved constant and every reference in a generated package. -/
def Package.rename (ρ : Equiv.Perm Lean.Name) (p : Package) : Package :=
  ⟨p.headers.map (fun e => (ρ e.1, ConstantRenaming.constant ρ e.2)),
    p.equations.map (ConstantRenaming.equation ρ)⟩

theorem addHeaders_rename (ρ : Equiv.Perm Lean.Name) {env env' : VEnv}
    {headers : List (Lean.Name × VConstant)} (h : addHeaders env headers = some env') :
    addHeaders (ConstantRenaming.environment ρ env)
      (headers.map (fun e => (ρ e.1, ConstantRenaming.constant ρ e.2))) =
        some (ConstantRenaming.environment ρ env') := by
  induction headers generalizing env with
  | nil => cases h; rfl
  | cons entry rest ih =>
    obtain ⟨next, inserted, remaining⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons, addHeaders, ConstantRenaming.addConst ρ inserted,
      Option.bind_some]
    exact ih remaining

theorem addEquations_rename (ρ : Equiv.Perm Lean.Name) (env : VEnv)
    (equations : List VDefEq) :
    addEquations (ConstantRenaming.environment ρ env)
      (equations.map (ConstantRenaming.equation ρ)) =
        ConstantRenaming.environment ρ (addEquations env equations) := by
  induction equations generalizing env with
  | nil => rfl
  | cons eq rest ih =>
    simp only [List.map_cons, addEquations, ← ConstantRenaming.addDefEq]
    exact ih _

/-- Package insertion commutes with a permutation of its complete generated data. -/
theorem rename_add (ρ : Equiv.Perm Lean.Name) {env env' : VEnv} {p : Package}
    (h : add env p = some env') :
    add (ConstantRenaming.environment ρ env) (p.rename ρ) =
      some (ConstantRenaming.environment ρ env') := by
  obtain ⟨next, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [add, Package.rename, addHeaders_rename ρ inserted, addEquations_rename]

end VibeMath.Research.GeneratedPackage
