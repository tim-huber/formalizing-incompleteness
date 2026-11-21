import Research.UnaryInductiveAdmission
import Research.GeneratedPackageRenaming

/-! Transport of recursive unary packages, including the recursive call in the
successor equation. The permutation must preserve the derived recursor name. -/

open Lean4Lean

namespace VibeMath.Research.UnaryInductiveAdmission

/-- Rename the explicit names, retaining the recursor suffix convention. -/
def Names.rename (ρ : Lean.Name → Lean.Name) (n : Names) : Names :=
  ⟨ρ n.typeName, ρ n.zeroName, ρ n.succName⟩

variable (ρ : Equiv.Perm Lean.Name) (n : Names)

/-- Every generated name and every occurrence in the package is transported. -/
theorem rename_package (hr : ρ n.recName = (n.rename ρ).recName) :
    (package n).rename ρ = package (n.rename ρ) := by
  simp only [package, GeneratedPackage.Package.rename, List.map_cons, List.map_nil,
    ConstantRenaming.constant, ConstantRenaming.equation, typeHeader, zeroHeader,
    succHeader, recHeader, zeroEquation, succEquation, premises, premiseLambdas,
    motiveType, zeroPremise, stepPremise, recursor, carrier, zero, succ,
    ConstantRenaming.expr, Names.rename, hr]

/-- Fresh recursive declarations can be renamed without changing their meaning. -/
theorem rename_add {env env' : VEnv} (hr : ρ n.recName = (n.rename ρ).recName)
    (h : add env n = some env') :
    add (ConstantRenaming.environment ρ env) (n.rename ρ) =
      some (ConstantRenaming.environment ρ env') := by
  rw [add_eq_package] at h ⊢
  rw [← rename_package ρ n hr]
  exact GeneratedPackage.rename_add ρ h

end VibeMath.Research.UnaryInductiveAdmission
