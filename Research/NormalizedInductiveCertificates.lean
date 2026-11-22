import Research.NormalizedInductiveAdmission
import Research.InductiveAssemblyAcceptance
import Research.InductiveAssemblyComputability

/-! Sound and complete finite numerical certificates for the semantic normalized
inductive rule. The correspondence here is between this specified normalized
rule and its finite checker, not with all native Lean declaration processing.
-/

open Lean4Lean

namespace VibeMath.Research.NormalizedInductiveAdmission

open FiniteCertificates GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations

private theorem headers_abstract {objects objects' : List VObject} {hs : List (Lean.Name × VConstant)}
    (h : addHeadersFinite objects hs = some objects') :
    addHeaders (environment objects) hs = some (environment objects') := by
  rw [← addHeadersFinite_correct, h]
  rfl

/-- Every successful abstract header update has the exact corresponding finite representation. -/
theorem headers_realize {objects : List VObject} {env' : VEnv} {hs : List (Lean.Name × VConstant)}
    (h : addHeaders (environment objects) hs = some env') :
    ∃ objects', addHeadersFinite objects hs = some objects' ∧ environment objects' = env' := by
  rw [← addHeadersFinite_correct] at h
  exact Option.map_eq_some_iff.mp h

/-- Accepted complete assembly obeys every premise of the semantic normalized rule. -/
theorem sound {objects : List VObject} {d : VInductDecl} {c : InductiveAssembly.Certificate}
    {r : InductiveAssembly.Result} (h : InductiveAssembly.assemble objects d c = some r) :
    Step (environment objects) d (environment r.2) := by
  obtain ⟨p, hp, _, hf⟩ := InductiveAssembly.assemble_phases h
  obtain ⟨hparse, familyObjects, hfamily, hm, hsource⟩ := InductivePreparation.phases hp
  obtain ⟨hfw, hfi⟩ := HeaderCertificates.add_checked hfamily
  obtain ⟨hcw, hci⟩ := HeaderCertificates.add_checked hsource
  obtain ⟨types, recursorObjects, eqs, ht, hh, hi, _, he, hg, hfinal⟩ := InductiveAssembly.finish_phases hf
  rw [hfinal, addEquationsFinite_correct]
  exact .intro hparse (HeaderCertificates.check_sound hfw) (headers_abstract hfi)
    (InductivePermissions.validate_sound hm) (HeaderCertificates.check_sound hcw) (headers_abstract hci)
    (headerChecks_sound hh) ht (headers_abstract hi) (equationChecks_sound he) hg

/-- Every semantic normalized step over a finite environment has assembly certificates.
All source and index certificates are obtained from ordinary typing, with no
assumed generated-header or generated-equation typing. -/
theorem complete {objects : List VObject} {d : VInductDecl} {env' : VEnv}
    (h : Step (environment objects) d env') :
    ∃ c r, InductiveAssembly.assemble objects d c = some r ∧ environment r.2 = env' := by
  cases h with
  | intro hp hfw hf hm hcw hc hh ht hr he hg =>
    obtain ⟨familyObjects, hfi, rfl⟩ := headers_realize hf
    obtain ⟨sourceObjects, hci, rfl⟩ := headers_realize hc
    obtain ⟨recursorObjects, hri, rfl⟩ := headers_realize hr
    obtain ⟨sourceCertificate, hs⟩ := InductivePreparation.complete hp hfw hfi hm hcw hci
    obtain ⟨headerCode, hheader⟩ := headerChecks_complete hh
    obtain ⟨equationCode, hequation⟩ := equationChecks_complete he
    have ha := InductiveAssembly.accepts (c := (headerCode, equationCode)) hs ht hheader hri hequation hg
    exact ⟨_, _, ha, addEquationsFinite_correct ..⟩

/-- The numerical assembly checker exactly presents the semantic normalized admission rule. -/
theorem certificate_iff (objects : List VObject) (d : VInductDecl) (env' : VEnv) :
    (∃ c r, InductiveAssembly.assemble objects d c = some r ∧ environment r.2 = env') ↔
      Step (environment objects) d env' := by
  constructor
  · rintro ⟨c, r, h, rfl⟩
    exact sound h
  · exact complete

end VibeMath.Research.NormalizedInductiveAdmission
