import Research.ConvertedInductiveNames
import Research.InductivePermissionMonotonicity

/-! Replay converted inductive admission over larger environments when its
source and generated names remain fresh. Every chronological semantic premise
is transported to its actual new stage.
-/

open Lean4Lean

namespace VibeMath.Research.ConvertedInductiveAdmission

open GeneratedPackage InductiveSourceParser InductiveRecursorInputs MutualHeaders MutualEquations

private theorem replay_prefix {env middle final larger : VEnv}
    {first rest : List (Lean.Name × VConstant)}
    (hf : addHeaders env first = some middle) (hr : addHeaders middle rest = some final)
    (hle : env ≤ larger) (fresh : ∀ n ∈ (first ++ rest).map Prod.fst, larger.constants n = none) :
    ∃ middle', addHeaders larger first = some middle' ∧ middle ≤ middle' ∧
      ∀ n ∈ rest.map Prod.fst, middle'.constants n = none := by
  obtain ⟨middle', hf', hm⟩ := addHeaders_replay hf hle (fun n hn => fresh n (by
    rw [List.map_append]
    exact List.mem_append_left _ hn))
  refine ⟨middle', hf', hm, ?_⟩
  intro n hn
  have habsent := addHeaders_fresh hr n hn
  have hnot : n ∉ first.map Prod.fst := by
    intro hmem
    obtain ⟨ci, hci⟩ := addHeaders_present hf n hmem
    rw [habsent] at hci
    cases hci
  rw [addHeaders_unchanged hf' hnot]
  apply fresh
  rw [List.map_append]
  exact List.mem_append_right _ hn

/-- A converted declaration can be replayed without replacing any earlier declaration. -/
theorem Step.replay {env env' larger : VEnv} {d : VInductDecl} (h : Step env d env')
    (hle : env ≤ larger) (fresh : ∀ n ∈ names d, larger.constants n = none) :
    ∃ larger', Step larger d larger' ∧ env' ≤ larger' := by
  cases h with
  | intro hp hfw hf hv hm hcw hc hh ht hr he hg =>
    rename_i familyEnv sourceEnv recursorEnv displayed b m types eqs
    let recHeaders := recursorHeaders (entries displayed.uvars m.2.1 b) (elimination m.2.1) types
      (parameters displayed.uvars m.2.1 b) (universes displayed.uvars m.2.1)
    have hrest : addHeaders familyEnv (InductiveSourceHeaders.constructors d ++ recHeaders) = some recursorEnv := by
      rw [addHeaders_append, hc]
      exact hr
    have hnames : (InductiveSourceHeaders.families d ++
        (InductiveSourceHeaders.constructors d ++ recHeaders)).map Prod.fst = names d := by
      simp only [List.map_append, recHeaders, recursor_names hp hv, names, NormalizedInductiveAdmission.names, List.append_assoc]
    obtain ⟨family', hf', lef, freshRest⟩ := replay_prefix hf hrest hle (by simpa only [hnames] using fresh)
    obtain ⟨source', hc', les, freshRec⟩ := replay_prefix hc hr lef freshRest
    obtain ⟨recursor', hr', ler⟩ := addHeaders_replay hr les freshRec
    refine ⟨addEquations recursor' eqs, ?_, addEquations_mono ler eqs⟩
    apply Step.intro hp _ hf' (hv.mono lef) (hm.mono lef) _ hc' (hh.mono les) ht hr' (he.mono ler) hg
    · intro header hmem
      obtain ⟨u, hu⟩ := hfw header hmem
      exact ⟨u, hu.mono hle⟩
    · intro header hmem
      obtain ⟨u, hu⟩ := hcw header hmem
      exact ⟨u, hu.mono lef⟩

end VibeMath.Research.ConvertedInductiveAdmission
