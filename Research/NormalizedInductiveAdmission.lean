import Research.InductiveObligationTyping

/-! A semantic rule for complete normalized inductive source blocks.
All premises use original source types, ordinary core typing, source-derived
permissions, and the actual generators. This does not cover native normalization,
definitionally equal parameter matching, or nested inductive translation.
-/

open Lean4Lean

namespace VibeMath.Research.NormalizedInductiveAdmission

open GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations

/-- Normalized inductive admission with chronological source and recursor stages.
No premise assumes generated-equation typing or accepts caller-chosen equations. -/
inductive Step : VEnv → VInductDecl → VEnv → Prop where
  | intro {env familyEnv sourceEnv recursorEnv : VEnv} {d : VInductDecl} {b : Block}
      {m : InductivePermissions.Metadata} {types : List VExpr} {eqs : List VDefEq} :
    parse d = some b →
    (∀ h ∈ InductiveSourceHeaders.families d, h.2.WF env) →
    addHeaders env (InductiveSourceHeaders.families d) = some familyEnv →
    InductivePermissions.Validated familyEnv d.uvars b m →
    (∀ h ∈ InductiveSourceHeaders.constructors d, h.2.WF familyEnv) →
    addHeaders familyEnv (InductiveSourceHeaders.constructors d) = some sourceEnv →
    HeaderObligations sourceEnv d.uvars m.2.1 b →
    minors (families (entries d.uvars m.2.1 b)) (InductiveRecursorInputs.constructors d.uvars m.2.1 b) = some types →
    addHeaders sourceEnv
      (recursorHeaders (entries d.uvars m.2.1 b) (elimination m.2.1) types
        (parameters d.uvars m.2.1 b) (universes d.uvars m.2.1)) = some recursorEnv →
    EquationObligations recursorEnv d.uvars m.2.1 b types →
    MutualEquations.generate (entries d.uvars m.2.1 b) (elimination m.2.1)
      (InductiveRecursorInputs.constructors d.uvars m.2.1 b) (parameters d.uvars m.2.1 b)
      (universes d.uvars m.2.1) = some eqs →
    Step env d (addEquations recursorEnv eqs)

/-- The chronological source insertions supply every exact original lookup. -/
theorem source_present {env familyEnv sourceEnv : VEnv} {d : VInductDecl}
    (hf : addHeaders env (InductiveSourceHeaders.families d) = some familyEnv)
    (hc : addHeaders familyEnv (InductiveSourceHeaders.constructors d) = some sourceEnv) :
    HeadersPresent sourceEnv d := by
  have hi : addHeaders env (InductiveSourceHeaders.families d ++ InductiveSourceHeaders.constructors d) =
      some sourceEnv := by
    rw [addHeaders_append, hf]
    exact hc
  have hl := addHeaders_lookup hi
  constructor
  · intro src hs
    exact hl (src.name, src.toVConstant)
      (List.mem_append_left _ (List.mem_map.mpr ⟨src, hs, rfl⟩))
  · intro src hs ctor hc
    exact hl (ctor.name, ctor.toVConstant)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨src, hs, List.mem_map.mpr ⟨ctor, hc, rfl⟩⟩))

theorem Step.monotone {env env' : VEnv} {d : VInductDecl} (h : Step env d env') : env ≤ env' := by
  cases h with
  | intro _ _ hf _ _ hc _ _ hr _ _ =>
    exact VEnv.LE.trans (addHeaders_monotone hf)
      (VEnv.LE.trans (addHeaders_monotone hc)
        (VEnv.LE.trans (addHeaders_monotone hr) (addEquations_monotone ..)))

/-- The semantic normalized rule preserves typing of every header and generated computation equation. -/
theorem Step.ordered {env env' : VEnv} {d : VInductDecl}
    (h : Step env d env') (henv : env.Ordered) : env'.Ordered := by
  cases h with
  | intro hp hfw hf _ hcw hc hh ht hr he hg =>
    have hfamily := (addHeaders_typed hfw hf).ordered henv
    have hsource := (addHeaders_typed hcw hc).ordered hfamily
    have hs := source_present hf hc
    have hrec := (addHeaders_typed (hh.headers_wf hsource hp hs ht) hr).ordered hsource
    have hle := addHeaders_monotone hr
    exact addEquations_ordered hrec _
      (he.equations_wf (hh.mono hle) hrec hp (hs.mono hle) ht hr hg)

end VibeMath.Research.NormalizedInductiveAdmission
