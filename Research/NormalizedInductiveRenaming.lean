import Research.InductiveInputRenaming
import Research.IndexObligationRenaming
import Research.InductivePermissionRenaming
import Research.NormalizedInductiveAdmission
import Research.GeneratedPackageRenaming

/-! Name-equivariance of the complete normalized inductive admission rule.
Every original header, source permission, generated plan, ordinary index
obligation, and final equation is transported through the actual insertion stages. -/

open Lean4Lean

namespace VibeMath.Research

namespace InductiveRenaming

open ConstantRenaming MutualHeaders InductiveGeneratedCertificates InductiveRecursorInputs

variable (ρ : Equiv.Perm Lean.Name)

theorem header_obligations {env : VEnv} {U : Nat} {large : Bool} {b : InductiveSourceParser.Block}
    (hr : RespectsSourceRecursors ρ b) (h : HeaderObligations env U large b) :
    HeaderObligations (environment ρ env) U large (block ρ b) := by
  constructor
  · simpa only [input_entries ρ U large hr, families, List.map_map, Function.comp_def, indexed_name]
      using h.1.map ρ.injective
  · intro c hc
    rw [input_constructors] at hc
    obtain ⟨c, hcmem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨rs, hreq, hholds⟩ := h.2 c hcmem
    simpa only [input_parameters, input_entries ρ U large hr, families,
      DependentRenaming.context, List.map_nil] using header_requests ρ hreq hholds

theorem equation_obligations {env : VEnv} {U : Nat} {large : Bool} {b : InductiveSourceParser.Block}
    {types : List VExpr} (hr : RespectsSourceRecursors ρ b) (h : EquationObligations env U large b types) :
    EquationObligations (environment ρ env) U large (block ρ b) (types.map (expr ρ)) := by
  intro c hc
  rw [input_constructors] at hc
  obtain ⟨c, hcmem, rfl⟩ := List.mem_map.mp hc
  obtain ⟨rs, hreq, hholds⟩ := h c hcmem
  simpa only [input_parameters, input_entries ρ U large hr,
    DependentRenaming.context, List.map_nil] using equation_requests ρ hreq hholds

end InductiveRenaming

namespace NormalizedInductiveAdmission

open ConstantRenaming GeneratedPackage InductiveRenaming

/-- The normalized semantic admission rule respects all coherent global-name permutations. -/
theorem Step.rename {env env' : VEnv} {d : VInductDecl} (h : Step env d env')
    (ρ : Equiv.Perm Lean.Name) (hr : AdmissionRenaming.RespectsRecursors ρ (.induct d)) :
    Step (environment ρ env) (AdmissionRenaming.inductDecl ρ d) (environment ρ env') := by
  cases h with
  | intro hp hfw hf hm hcw hc hh ht hi he hg =>
    rename_i familyEnv sourceEnv recursorEnv b m types eqs
    have hrs := respects_source ρ hp hr
    rw [← addEquations_rename]
    refine Step.intro (sourceEnv := environment ρ sourceEnv) (b := block ρ b) (m := metadata ρ m) (types := types.map (expr ρ))
      (InductiveRenaming.parse ρ hp) ?_ ?_ (validated ρ hm) ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end NormalizedInductiveAdmission

end VibeMath.Research
