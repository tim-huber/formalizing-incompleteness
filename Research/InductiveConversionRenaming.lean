import Research.InductiveSourceConversions
import Research.DeclarationRenaming

/-! Equivariance of complete checked source conversions, including transport of
the coherent recursor-name condition from the original to the displayed source. -/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceConversions

open ConstantRenaming AdmissionRenaming

variable (ρ : Equiv.Perm Lean.Name)

theorem Header.rename {env : VEnv} {source target : VConstVal} (h : Header env source target) :
    Header (environment ρ env) (constVal ρ source) (constVal ρ target) := by
  obtain ⟨u, he⟩ := h.conversion
  exact ⟨congrArg ρ h.name, h.universes, u, equality ρ (maps ρ env) he⟩

theorem Family.rename {env : VEnv} {source target : VInductiveType} (h : Family env source target) :
    Family (environment ρ env) (inductiveType ρ source) (inductiveType ρ target) := by
  refine ⟨h.header.rename ρ, ?_⟩
  change List.Forall₂ _ (source.ctors.map (constVal ρ)) (target.ctors.map (constVal ρ))
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.constructors.imp (fun _ _ hc => hc.rename ρ)

theorem Conversion.rename {env : VEnv} {source target : VInductDecl} (h : Conversion env source target) :
    Conversion (environment ρ env) (inductDecl ρ source) (inductDecl ρ target) := by
  refine ⟨h.universes, h.parameters, ?_⟩
  change List.Forall₂ _ (source.types.map (inductiveType ρ)) (target.types.map (inductiveType ρ))
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.families.imp (fun _ _ hf => hf.rename ρ)

/-- All family names are preserved, so the same permutation respects their generated suffixes. -/
theorem Conversion.respectsRecursors {env : VEnv} {source target : VInductDecl}
    (h : Conversion env source target) (hr : RespectsRecursors ρ (.induct source)) :
    RespectsRecursors ρ (.induct target) := by
  intro t ht
  have hn : t.name ∈ source.types.map (fun src => src.name) := by
    rw [← family_names h.families]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨s, hs, he⟩ := List.mem_map.mp hn
  rw [← he]
  exact hr s hs

end VibeMath.Research.InductiveSourceConversions
