import Research.InductivePreparation
import Research.InductiveConversionCertificates

/-! Prepare an inductive declaration through a checked displayed representation.
Conversions and permissions are checked after the original family headers and
before any original constructor or generated recursor has been inserted. -/

open Lean4Lean

namespace VibeMath.Research.ConvertedInductivePreparation

open FiniteCertificates InductiveSourceParser

/-- Original header proofs, displayed field proofs, and complete source conversions. -/
abbrev Certificate := InductivePreparation.Certificate × InductiveConversionCertificates.Certificate
/-- Parsed displayed interfaces, computed permissions, and retained original source headers. -/
abbrev Prepared := InductivePreparation.Prepared

/-- Check the complete conversion and permissions before inserting any original constructor. -/
def prepare (objects : List VObject) (source displayed : VInductDecl) (c : Certificate) : Option Prepared := do
  let b ← parse displayed
  let familyObjects ← HeaderCertificates.add objects (InductiveSourceHeaders.families source) c.1.1.1
  if InductiveConversionCertificates.check familyObjects source displayed c.2 then do
    let m ← InductivePermissions.validate familyObjects displayed.uvars b c.1.2
    let sourceObjects ← HeaderCertificates.add familyObjects (InductiveSourceHeaders.constructors source) c.1.1.2
    return (b, m, sourceObjects)
  else none

theorem phases {objects : List VObject} {source displayed : VInductDecl} {c : Certificate} {p : Prepared}
    (h : prepare objects source displayed c = some p) :
    parse displayed = some p.1 ∧ ∃ familyObjects,
      HeaderCertificates.add objects (InductiveSourceHeaders.families source) c.1.1.1 = some familyObjects ∧
      InductiveConversionCertificates.check familyObjects source displayed c.2 = true ∧
      InductivePermissions.validate familyObjects displayed.uvars p.1 c.1.2 = some p.2.1 ∧
      HeaderCertificates.add familyObjects (InductiveSourceHeaders.constructors source) c.1.1.2 = some p.2.2 := by
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨familyObjects, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hv
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sourceObjects, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨hb, familyObjects, hf, hv, hm, hs⟩

theorem source_update {objects : List VObject} {source displayed : VInductDecl} {c : Certificate} {p : Prepared}
    (h : prepare objects source displayed c = some p) :
    InductiveSourceHeaders.add objects source c.1.1 = some p.2.2 := by
  obtain ⟨_, middle, hf, _, _, hc⟩ := phases h
  simp [InductiveSourceHeaders.add, hf, hc]

/-- Original source lookups and ordering follow from actual chronological insertions. -/
theorem sound {objects : List VObject} {source displayed : VInductDecl} {c : Certificate} {p : Prepared}
    (henv : (environment objects).Ordered) (h : prepare objects source displayed c = some p) :
    parse displayed = some p.1 ∧ (environment p.2.2).Ordered ∧ HeadersPresent (environment p.2.2) source :=
  ⟨(phases h).1, InductiveSourceHeaders.ordered (source_update h) henv,
    InductiveSourceHeaders.present (source_update h)⟩

/-- Every specified chronological preparation with checked conversions has finite certificates. -/
theorem complete {objects familyObjects sourceObjects : List VObject} {source displayed : VInductDecl}
    {b : Block} {m : InductivePermissions.Metadata} (hp : parse displayed = some b)
    (hf : ∀ h ∈ InductiveSourceHeaders.families source, h.2.WF (environment objects))
    (hi : GeneratedPackage.addHeadersFinite objects (InductiveSourceHeaders.families source) = some familyObjects)
    (hv : InductiveSourceConversions.Conversion (environment familyObjects) source displayed)
    (hm : InductivePermissions.Validated (environment familyObjects) displayed.uvars b m)
    (hc : ∀ h ∈ InductiveSourceHeaders.constructors source, h.2.WF (environment familyObjects))
    (hs : GeneratedPackage.addHeadersFinite familyObjects (InductiveSourceHeaders.constructors source) = some sourceObjects) :
    ∃ c, prepare objects source displayed c = some (b, m, sourceObjects) := by
  obtain ⟨familyCertificates, hf⟩ := HeaderCertificates.add_complete hf hi
  obtain ⟨constructorCertificates, hc⟩ := HeaderCertificates.add_complete hc hs
  obtain ⟨fieldCertificates, hm⟩ := InductivePermissions.validate_complete hm
  obtain ⟨conversions, hv⟩ := InductiveConversionCertificates.check_complete hv
  exact ⟨(((familyCertificates, constructorCertificates), fieldCertificates), conversions),
    by simp [prepare, hp, hf, hv, hm, hc]⟩

end VibeMath.Research.ConvertedInductivePreparation
