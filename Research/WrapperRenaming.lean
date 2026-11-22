import Research.GeneratedPackageRenaming
import Research.WrapperAdmission

/-! Transport the generated wrapper package under a name permutation that
preserves its derived recursor name. No typing proof is replaced by a native oracle. -/

open Lean4Lean

namespace VibeMath.Research.WrapperAdmission

/-- Rename both explicit names; the recursor remains derived from the type name. -/
def Names.rename (ρ : Lean.Name → Lean.Name) (n : Names) : Names :=
  ⟨ρ n.typeName, ρ n.ctorName⟩

variable (ρ : Equiv.Perm Lean.Name) (n : Names)

@[simp] theorem rename_typeHeader : ConstantRenaming.constant ρ typeHeader = typeHeader := rfl

@[simp] theorem rename_ctorHeader :
    ConstantRenaming.constant ρ (ctorHeader n) = ctorHeader (n.rename ρ) := rfl

@[simp] theorem rename_recHeader :
    ConstantRenaming.constant ρ (recHeader n) = recHeader (n.rename ρ) := rfl

/-- All occurrences of the recursor in its generated equation follow the same
renaming as its declaration. -/
theorem rename_equation (hr : ρ n.recName = (n.rename ρ).recName) :
    ConstantRenaming.equation ρ (equation n) = equation (n.rename ρ) := by
  simp only [ConstantRenaming.equation, ConstantRenaming.expr, equation, ruleLambdas,
    motiveType, minorType, carrier, construct, Names.rename, hr]

/-- A wrapper update commutes with a permutation preserving its recursor suffix. -/
theorem rename_add {env env' : VEnv} (hr : ρ n.recName = (n.rename ρ).recName)
    (h : add env n = some env') :
    add (ConstantRenaming.environment ρ env) (n.rename ρ) =
      some (ConstantRenaming.environment ρ env') := by
  rw [add_eq_package] at h ⊢
  have hp : (package n).rename ρ = package (n.rename ρ) := by
    simp [package, GeneratedPackage.Package.rename, rename_equation ρ n hr, Names.rename, hr]
  rw [← hp]
  exact GeneratedPackage.rename_add ρ h

end VibeMath.Research.WrapperAdmission
