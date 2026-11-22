import Research.NormalizedInductiveAdmission

/-! Exact introduced names and package observations for normalized admission. -/

open Lean4Lean

namespace VibeMath.Research.NormalizedInductiveAdmission

open GeneratedPackage InductiveSourceParser InductiveRecursorInputs MutualHeaders MutualEquations

/-- All original family and constructor names, followed by their standard recursor names. -/
def names (d : VInductDecl) : List Lean.Name :=
  (InductiveSourceHeaders.families d).map Prod.fst ++
    (InductiveSourceHeaders.constructors d).map Prod.fst ++ d.types.map (fun src => .str src.name "rec")

theorem recursor_names {d : VInductDecl} {b : Block} (hp : parse d = some b)
    (large : Bool) (types : List VExpr) :
    (recursorHeaders (entries d.uvars large b) (elimination large) types
      (parameters d.uvars large b) (universes d.uvars large)).map Prod.fst =
        d.types.map (fun src => .str src.name "rec") := by
  have hn := (parse_sound hp).2.2.names
  have hm := congrArg (List.map (fun n => Lean.Name.str n "rec")) hn
  simpa only [recursorHeaders, entries, List.map_map, Function.comp_def] using hm

/-- Forgetting the semantic premises leaves the exact three-stage generated package update. -/
theorem Step.package {env env' : VEnv} {d : VInductDecl} (h : Step env d env') :
    ∃ p : Package, add env p = some env' ∧ p.headers.map Prod.fst = names d := by
  cases h with
  | intro hp hfw hf hm hcw hc hh ht hr he hg =>
    rename_i familyEnv sourceEnv recursorEnv b m types eqs
    refine ⟨⟨InductiveSourceHeaders.families d ++ InductiveSourceHeaders.constructors d ++
      recursorHeaders (entries d.uvars m.2.1 b) (elimination m.2.1) types
        (parameters d.uvars m.2.1 b) (universes d.uvars m.2.1), eqs⟩, ?_, ?_⟩
    · simp only [add, addHeaders_append, hf, Option.bind_some, hc, hr, Option.map_some]
    · simp only [List.map_append, recursor_names hp, names]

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

end VibeMath.Research.NormalizedInductiveAdmission
