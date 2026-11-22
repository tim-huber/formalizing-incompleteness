import Research.NormalizedInductiveRenaming
import Research.ConvertedInductiveAdmission
import Research.InductiveConversionRenaming

/-! Coherent global renaming of chronological converted inductive admission. -/

open Lean4Lean

namespace VibeMath.Research

namespace ConvertedInductiveAdmission

open ConstantRenaming GeneratedPackage InductiveRenaming

/-- The converted semantic admission rule respects all coherent global-name permutations. -/
theorem Step.rename {env env' : VEnv} {d : VInductDecl} (h : Step env d env')
    (ρ : Equiv.Perm Lean.Name) (hr : AdmissionRenaming.RespectsRecursors ρ (.induct d)) :
    Step (environment ρ env) (AdmissionRenaming.inductDecl ρ d) (environment ρ env') := by
  cases h with
  | intro hp hfw hf hv hm hcw hc hh ht hi he hg =>
    rename_i familyEnv sourceEnv recursorEnv displayed b m types eqs
    have hrs := respects_source ρ hp (hv.respectsRecursors ρ hr)
    rw [← addEquations_rename]
    refine Step.intro (sourceEnv := environment ρ sourceEnv) (b := block ρ b) (m := metadata ρ m) (types := types.map (expr ρ))
      (InductiveRenaming.parse ρ hp) ?_ ?_ (hv.rename ρ) (validated ρ hm) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [family_headers]
      intro x hx
      obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp hx
      exact constant_wf ρ (maps ρ env) (hfw x hxmem)
    · rw [family_headers]
      exact addHeaders_rename ρ hf
    · rw [constructor_headers]
      intro x hx
      obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp hx
      exact constant_wf ρ (maps ρ familyEnv) (hcw x hxmem)
    · rw [constructor_headers]
      exact addHeaders_rename ρ hc
    · exact header_obligations ρ hrs hh
    · simpa only [AdmissionRenaming.inductDecl, metadata, input_entries ρ _ _ hrs,
        families, input_constructors] using minors ρ ht
    · simpa only [AdmissionRenaming.inductDecl, metadata, input_entries ρ _ _ hrs,
        input_parameters, recursor_headers] using addHeaders_rename ρ hi
    · exact equation_obligations ρ hrs he
    · simpa only [AdmissionRenaming.inductDecl, metadata, input_entries ρ _ _ hrs,
        input_constructors, input_parameters] using generate_equations ρ hg

end ConvertedInductiveAdmission

end VibeMath.Research
