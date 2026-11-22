import Research.NormalizedInductiveAdmission
import Research.InductiveSourceConversions
import Research.InductiveInterfaceTyping

/-! Chronological inductive admission through a checked source representation.
The environment retains the original family and constructor headers. A complete
typed conversion permits the generators to use a different displayed source.
This rule does not assert that native normalization always supplies that source. -/

open Lean4Lean

namespace VibeMath.Research.ConvertedInductiveAdmission

open GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations

/-- Admit the actual source, using only checked conversions and generated equations. -/
inductive Step : VEnv → VInductDecl → VEnv → Prop where
  | intro {env familyEnv sourceEnv recursorEnv : VEnv} {source displayed : VInductDecl} {b : Block}
      {m : InductivePermissions.Metadata} {types : List VExpr} {eqs : List VDefEq} :
    parse displayed = some b →
    (∀ h ∈ InductiveSourceHeaders.families source, h.2.WF env) →
    addHeaders env (InductiveSourceHeaders.families source) = some familyEnv →
    InductiveSourceConversions.Conversion familyEnv source displayed →
    InductivePermissions.Validated familyEnv displayed.uvars b m →
    (∀ h ∈ InductiveSourceHeaders.constructors source, h.2.WF familyEnv) →
    addHeaders familyEnv (InductiveSourceHeaders.constructors source) = some sourceEnv →
    HeaderObligations sourceEnv displayed.uvars m.2.1 b →
    minors (families (entries displayed.uvars m.2.1 b))
      (InductiveRecursorInputs.constructors displayed.uvars m.2.1 b) = some types →
    addHeaders sourceEnv
      (recursorHeaders (entries displayed.uvars m.2.1 b) (elimination m.2.1) types
        (parameters displayed.uvars m.2.1 b) (universes displayed.uvars m.2.1)) = some recursorEnv →
    EquationObligations recursorEnv displayed.uvars m.2.1 b types →
    MutualEquations.generate (entries displayed.uvars m.2.1 b) (elimination m.2.1)
      (InductiveRecursorInputs.constructors displayed.uvars m.2.1 b) (parameters displayed.uvars m.2.1 b)
      (universes displayed.uvars m.2.1) = some eqs →
    Step env source (addEquations recursorEnv eqs)

theorem Step.monotone {env env' : VEnv} {d : VInductDecl} (h : Step env d env') : env ≤ env' := by
  cases h with
  | intro _ _ hf _ _ _ hc _ _ hr _ _ =>
    exact VEnv.LE.trans (addHeaders_monotone hf)
      (VEnv.LE.trans (addHeaders_monotone hc)
        (VEnv.LE.trans (addHeaders_monotone hr) (addEquations_monotone ..)))

/-- The original headers and every generated equation are well formed at their insertion stages. -/
theorem Step.ordered {env env' : VEnv} {d : VInductDecl}
    (h : Step env d env') (henv : env.Ordered) : env'.Ordered := by
  cases h with
  | intro hp hfw hf hv _ hcw hc hh ht hr he hg =>
    have hfamily := (addHeaders_typed hfw hf).ordered henv
    have hsource := (addHeaders_typed hcw hc).ordered hfamily
    have hs := (hv.mono (addHeaders_monotone hc)).of_present hsource
      (NormalizedInductiveAdmission.source_present hf hc)
    have hrec := (addHeaders_typed (hh.interface_headers_wf hsource hp hs ht) hr).ordered hsource
    have hle := addHeaders_monotone hr
    exact addEquations_ordered hrec _
      (he.interface_equations_wf (hh.mono hle) hrec hp (hs.mono hle) ht hr hg)

end VibeMath.Research.ConvertedInductiveAdmission
