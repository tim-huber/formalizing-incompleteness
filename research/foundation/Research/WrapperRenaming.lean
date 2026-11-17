import Research.EnvironmentRenaming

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
  unfold add at h ⊢
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have h₁' := ConstantRenaming.addConst ρ h₁
  have h₂' := ConstantRenaming.addConst ρ h₂
  have h₃' := ConstantRenaming.addConst ρ h₃
  simp only [rename_typeHeader, rename_ctorHeader, rename_recHeader, hr] at h₁' h₂' h₃'
  change (do
    let env ← (ConstantRenaming.environment ρ env).addConst (ρ n.typeName) typeHeader
    let env ← env.addConst (ρ n.ctorName) (ctorHeader (n.rename ρ))
    let env ← env.addConst (n.rename ρ).recName (recHeader (n.rename ρ))
    pure (env.addDefEq (equation (n.rename ρ)))) = _
  rw [h₁']
  dsimp
  rw [h₂']
  dsimp
  rw [h₃']
  simp [ConstantRenaming.addDefEq, rename_equation ρ n hr]

end VibeMath.Research.WrapperAdmission
