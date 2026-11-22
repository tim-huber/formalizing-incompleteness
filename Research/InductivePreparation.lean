import Research.InductiveSourceHeaders
import Research.InductivePermissions

/-! Prepare a normalized inductive block using only checked source data.
The field metadata and elimination permissions are checked in the family-only
environment, before any new constructor or recursor is introduced.
-/

open Lean4Lean

namespace VibeMath.Research.InductivePreparation

open FiniteCertificates InductiveSourceParser

/-- Header proof lists for both phases, followed by exact constructor-field certificates. -/
abbrev Certificate := InductiveSourceHeaders.Certificate × InductivePermissions.Certificate

/-- Parsed source interfaces, certified permissions, and the resulting original source headers. -/
abbrev Prepared := Block × InductivePermissions.Metadata × List VObject

/-- Check source families, certify permissions, then check and insert source constructors. -/
def prepare (objects : List VObject) (d : VInductDecl) (c : Certificate) : Option Prepared := do
  let b ← parse d
  let familyObjects ← HeaderCertificates.add objects (InductiveSourceHeaders.families d) c.1.1
  let m ← InductivePermissions.validate familyObjects d.uvars b c.2
  let sourceObjects ← HeaderCertificates.add familyObjects (InductiveSourceHeaders.constructors d) c.1.2
  return (b, m, sourceObjects)

/-- Accepted preparation retains the exact chronological source phases and source-derived metadata. -/
theorem phases {objects : List VObject} {d : VInductDecl} {c : Certificate} {p : Prepared}
    (h : prepare objects d c = some p) :
    parse d = some p.1 ∧ ∃ familyObjects,
      HeaderCertificates.add objects (InductiveSourceHeaders.families d) c.1.1 = some familyObjects ∧
      InductivePermissions.validate familyObjects d.uvars p.1 c.2 = some p.2.1 ∧
      HeaderCertificates.add familyObjects (InductiveSourceHeaders.constructors d) c.1.2 = some p.2.2 := by
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨familyObjects, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sourceObjects, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨hb, familyObjects, hf, hm, hs⟩

theorem source_update {objects : List VObject} {d : VInductDecl} {c : Certificate} {p : Prepared}
    (h : prepare objects d c = some p) : InductiveSourceHeaders.add objects d c.1 = some p.2.2 := by
  obtain ⟨_, middle, hf, _, hc⟩ := phases h
  simp [InductiveSourceHeaders.add, hf, hc]

/-- Source lookups and source ordering follow from accepted preparation, rather than external hypotheses. -/
theorem sound {objects : List VObject} {d : VInductDecl} {c : Certificate} {p : Prepared}
    (henv : (environment objects).Ordered) (h : prepare objects d c = some p) :
    parse d = some p.1 ∧ (environment p.2.2).Ordered ∧ HeadersPresent (environment p.2.2) d :=
  ⟨(phases h).1, InductiveSourceHeaders.ordered (source_update h) henv,
    InductiveSourceHeaders.present (source_update h)⟩

/-- Permission evidence is checked strictly before any new constructor is inserted. -/
theorem permissions {objects : List VObject} {d : VInductDecl} {c : Certificate} {p : Prepared}
    (h : prepare objects d c = some p) :
    ∃ familyObjects,
      HeaderCertificates.add objects (InductiveSourceHeaders.families d) c.1.1 = some familyObjects ∧
      InductivePermissions.Validated (environment familyObjects) d.uvars p.1 p.2.1 := by
  obtain ⟨_, middle, hf, hm, _⟩ := phases h
  exact ⟨middle, hf, InductivePermissions.validate_sound hm⟩

/-- Every parsed block with valid source types and metadata has preparation certificates.
Freshness remains an explicit, executable insertion condition at each source stage. -/
theorem complete {objects familyObjects sourceObjects : List VObject} {d : VInductDecl}
    {b : Block} {m : InductivePermissions.Metadata} (hp : parse d = some b)
    (hf : ∀ h ∈ InductiveSourceHeaders.families d, h.2.WF (environment objects))
    (hi : GeneratedPackage.addHeadersFinite objects (InductiveSourceHeaders.families d) = some familyObjects)
    (hm : InductivePermissions.Validated (environment familyObjects) d.uvars b m)
    (hc : ∀ h ∈ InductiveSourceHeaders.constructors d, h.2.WF (environment familyObjects))
    (hs : GeneratedPackage.addHeadersFinite familyObjects (InductiveSourceHeaders.constructors d) = some sourceObjects) :
    ∃ c, prepare objects d c = some (b, m, sourceObjects) := by
  obtain ⟨familyCertificates, hf⟩ := HeaderCertificates.add_complete hf hi
  obtain ⟨constructorCertificates, hc⟩ := HeaderCertificates.add_complete hc hs
  obtain ⟨fieldCertificates, hm⟩ := InductivePermissions.validate_complete hm
  exact ⟨((familyCertificates, constructorCertificates), fieldCertificates),
    by simp [prepare, hp, hf, hm, hc]⟩

end VibeMath.Research.InductivePreparation
