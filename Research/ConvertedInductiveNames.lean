import Research.ConvertedInductiveAdmission
import Research.NormalizedInductiveNames

/-! Exact introduced names and package observations for converted admission. -/

open Lean4Lean

namespace VibeMath.Research.ConvertedInductiveAdmission

open GeneratedPackage InductiveSourceParser InductiveRecursorInputs MutualHeaders MutualEquations

/-- The converted rule introduces exactly the original source and standard recursor names. -/
abbrev names := NormalizedInductiveAdmission.names

theorem recursor_names {env : VEnv} {source displayed : VInductDecl} {b : Block}
    (hp : parse displayed = some b) (hv : InductiveSourceConversions.Conversion env source displayed)
    (large : Bool) (types : List VExpr) :
    (recursorHeaders (entries displayed.uvars large b) (elimination large) types
      (parameters displayed.uvars large b) (universes displayed.uvars large)).map Prod.fst =
        source.types.map (fun src => .str src.name "rec") := by
  rw [NormalizedInductiveAdmission.recursor_names hp]
  have hn := congrArg (List.map (fun n => Lean.Name.str n "rec"))
    (InductiveSourceConversions.family_names hv.families)
  simpa only [List.map_map, Function.comp_def] using hn

/-- Forgetting the semantic premises leaves the exact three-stage generated package update. -/
theorem Step.package {env env' : VEnv} {d : VInductDecl} (h : Step env d env') :
    ∃ p : Package, add env p = some env' ∧ p.headers.map Prod.fst = names d := by
  cases h with
  | intro hp hfw hf hv hm hcw hc hh ht hr he hg =>
    rename_i familyEnv sourceEnv recursorEnv displayed b m types eqs
    refine ⟨⟨InductiveSourceHeaders.families d ++ InductiveSourceHeaders.constructors d ++
      recursorHeaders (entries displayed.uvars m.2.1 b) (elimination m.2.1) types
        (parameters displayed.uvars m.2.1 b) (universes displayed.uvars m.2.1), eqs⟩, ?_, ?_⟩
    · simp only [add, addHeaders_append, hf, Option.bind_some, hc, hr, Option.map_some]
    · simp only [List.map_append, recursor_names hp hv, names, NormalizedInductiveAdmission.names]

theorem Step.fresh {env env' : VEnv} {d : VInductDecl} (h : Step env d env') :
    ∀ n ∈ names d, env.constants n = none := by
  obtain ⟨p, ha, hn⟩ := h.package
  rw [← hn]
  exact GeneratedPackage.fresh ha

theorem Step.present {env env' : VEnv} {d : VInductDecl} (h : Step env d env') :
    ∀ n ∈ names d, env'.contains n := by
  obtain ⟨p, ha, hn⟩ := h.package
  rw [← hn]
  exact GeneratedPackage.present ha

theorem Step.unchanged {env env' : VEnv} {d : VInductDecl} (h : Step env d env')
    {n : Lean.Name} (hn : n ∉ names d) : env'.constants n = env.constants n := by
  obtain ⟨p, ha, hp⟩ := h.package
  apply GeneratedPackage.unchanged ha
  rwa [hp]

end VibeMath.Research.ConvertedInductiveAdmission
