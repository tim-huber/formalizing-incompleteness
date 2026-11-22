import Research.ConvertedInductiveAdmission
import Research.ConvertedInductivePreparation
import Research.NormalizedInductiveCertificates

/-! Sound and complete finite certificates for converted inductive admission.
The displayed source is certificate data; its complete conversion from the
actual source is checked before generation. This does not assume a native
normalization algorithm or authorize caller-supplied computation equations. -/

open Lean4Lean

namespace VibeMath.Research.ConvertedInductiveAdmission

open FiniteCertificates GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations

/-- A displayed source, chronological source certificates, and generated index certificates. -/
abbrev Certificate := VInductDecl × ConvertedInductivePreparation.Certificate × InductiveAssembly.IndexCertificate
/-- Computed permissions and the complete resulting finite environment. -/
abbrev Result := InductiveAssembly.Result

/-- Check the displayed source conversion, then assemble its exact generated recursor package. -/
def assemble (objects : List VObject) (source : VInductDecl) (c : Certificate) : Option Result := do
  let p ← ConvertedInductivePreparation.prepare objects source c.1 c.2.1
  let final ← InductiveAssembly.finish p.2.2 c.1.uvars p.1 p.2.1.2.1 c.2.2
  return (p.2.1, final)

theorem assemble_phases {objects : List VObject} {source : VInductDecl} {c : Certificate} {r : Result}
    (h : assemble objects source c = some r) :
    ∃ p, ConvertedInductivePreparation.prepare objects source c.1 c.2.1 = some p ∧
      r.1 = p.2.1 ∧ InductiveAssembly.finish p.2.2 c.1.uvars p.1 p.2.1.2.1 c.2.2 = some r.2 := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨final, hf, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨p, hp, rfl, hf⟩

private theorem headers_abstract {objects objects' : List VObject} {hs : List (Lean.Name × VConstant)}
    (h : addHeadersFinite objects hs = some objects') :
    addHeaders (environment objects) hs = some (environment objects') := by
  rw [← addHeadersFinite_correct, h]
  rfl

/-- Accepted assembly satisfies every chronological premise of the converted rule. -/
theorem sound {objects : List VObject} {source : VInductDecl} {c : Certificate} {r : Result}
    (h : assemble objects source c = some r) : Step (environment objects) source (environment r.2) := by
  obtain ⟨p, hp, _, hf⟩ := assemble_phases h
  obtain ⟨hparse, familyObjects, hfamily, hv, hm, hsource⟩ := ConvertedInductivePreparation.phases hp
  obtain ⟨hfw, hfi⟩ := HeaderCertificates.add_checked hfamily
  obtain ⟨hcw, hci⟩ := HeaderCertificates.add_checked hsource
  obtain ⟨types, recursorObjects, eqs, ht, hh, hi, _, he, hg, hfinal⟩ := InductiveAssembly.finish_phases hf
  rw [hfinal, addEquationsFinite_correct]
  exact .intro hparse (HeaderCertificates.check_sound hfw) (headers_abstract hfi)
    (InductiveConversionCertificates.check_sound hv) (InductivePermissions.validate_sound hm)
    (HeaderCertificates.check_sound hcw) (headers_abstract hci)
    (headerChecks_sound hh) ht (headers_abstract hi) (equationChecks_sound he) hg

/-- Every semantic converted step over a finite environment has complete assembly certificates. -/
theorem complete {objects : List VObject} {source : VInductDecl} {env' : VEnv}
    (h : Step (environment objects) source env') :
    ∃ c r, assemble objects source c = some r ∧ environment r.2 = env' := by
  cases h with
  | intro hp hfw hf hv hm hcw hc hh ht hr he hg =>
    obtain ⟨familyObjects, hfi, rfl⟩ := NormalizedInductiveAdmission.headers_realize hf
    obtain ⟨sourceObjects, hci, rfl⟩ := NormalizedInductiveAdmission.headers_realize hc
    obtain ⟨recursorObjects, hri, rfl⟩ := NormalizedInductiveAdmission.headers_realize hr
    rename_i displayed b m types eqs
    obtain ⟨sourceCertificate, hs⟩ := ConvertedInductivePreparation.complete hp hfw hfi hv hm hcw hci
    obtain ⟨headerCode, hheader⟩ := headerChecks_complete hh
    obtain ⟨equationCode, hequation⟩ := equationChecks_complete he
    have hf := InductiveAssembly.finish_accepts (c := (headerCode, equationCode)) ht hheader hri hequation hg
    have ha : assemble objects source (displayed, sourceCertificate, (headerCode, equationCode)) =
        some (m, addEquationsFinite recursorObjects eqs) := by
      simp [assemble, hs, hf]
    exact ⟨_, _, ha, addEquationsFinite_correct ..⟩

theorem certificate_iff (objects : List VObject) (source : VInductDecl) (env' : VEnv) :
    (∃ c r, assemble objects source c = some r ∧ environment r.2 = env') ↔
      Step (environment objects) source env' := by
  constructor
  · rintro ⟨c, r, h, rfl⟩
    exact sound h
  · exact complete

end VibeMath.Research.ConvertedInductiveAdmission
