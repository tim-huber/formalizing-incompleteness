import Research.PolynomialEquationRenaming
import Research.PolynomialChecker

/-! Transport of complete polynomial packages and their successful admission. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialAdmission

/-- Rename all global names of the signature, preserving the field descriptions. -/
def Schema.rename (ρ : Lean.Name → Lean.Name) (s : Schema) : Schema :=
  ⟨ρ s.typeName, s.constructors.map (PolynomialRenaming.constructor ρ)⟩

variable (ρ : Equiv.Perm Lean.Name) (s : Schema)

/-- Renaming transports every header and every complete generated computation equation. -/
theorem rename_package (hr : ρ (.str s.typeName "rec") = .str (ρ s.typeName) "rec") :
    (package s.typeName s.constructors).rename ρ =
      package (s.rename ρ).typeName (s.rename ρ).constructors := by
  unfold package GeneratedPackage.Package.rename Schema.rename
  rw [PolynomialRenaming.headers ρ _ _ hr, PolynomialRenaming.equations ρ _ _ hr]

/-- Fresh polynomial declarations can be uniformly renamed without changing their generated rules. -/
theorem rename_add {env env' : VEnv}
    (hr : ρ (.str s.typeName "rec") = .str (ρ s.typeName) "rec")
    (h : add env s.typeName s.constructors = some env') :
    add (ConstantRenaming.environment ρ env) (s.rename ρ).typeName (s.rename ρ).constructors =
      some (ConstantRenaming.environment ρ env') := by
  unfold add at h ⊢
  rw [← rename_package ρ s hr]
  exact GeneratedPackage.rename_add ρ h

end VibeMath.Research.PolynomialAdmission
