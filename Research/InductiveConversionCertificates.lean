import Research.InductiveSourceConversions
import Research.HeaderCertificates
import Research.PairedCertificates

/-! Finite ordinary-core certificates for a whole inductive source conversion.
Every original family and constructor has exactly one checked counterpart.
Names, universe counts, parameter count, and constructor positions are retained. -/

open Lean4Lean

namespace VibeMath.Research.InductiveConversionCertificates

open CoreSteps FiniteCertificates InductiveSourceConversions

/-- A sort and a core equality trace for one displayed type conversion. -/
abbrev HeaderCertificate := VLevel × Nat
/-- A family certificate includes every constructor in its original position. -/
abbrev FamilyCertificate := HeaderCertificate × List HeaderCertificate
/-- One certificate per family, including its complete constructor list. -/
abbrev Certificate := List FamilyCertificate

/-- Check exact header metadata and an ordinary typed equality between the two types. -/
def header (objects : List VObject) (source target : VConstVal) (c : HeaderCertificate) : Bool :=
  decide (target.name = source.name ∧ target.uvars = source.uvars) &&
    TraceCertificates.checkCode objects
      ⟨source.uvars, [], source.type, target.type, .sort c.1⟩ c.2

theorem header_sound {objects : List VObject} {source target : VConstVal} {c : HeaderCertificate}
    (h : header objects source target c = true) : Header (environment objects) source target := by
  obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.mp h
  have hm : target.name = source.name ∧ target.uvars = source.uvars := of_decide_eq_true hm
  exact ⟨hm.1, hm.2, c.1, (TraceCertificates.numerical_certificate_iff objects _).mp ⟨c.2, ht⟩⟩

theorem header_complete {objects : List VObject} {source target : VConstVal}
    (h : Header (environment objects) source target) : ∃ c, header objects source target c = true := by
  obtain ⟨u, ht⟩ := h.conversion
  obtain ⟨code, hc⟩ := (TraceCertificates.numerical_certificate_iff objects
    (⟨source.uvars, [], source.type, target.type, .sort u⟩ : Judgment)).mpr ht
  exact ⟨(u, code), by simp only [header, h.name, h.universes, and_self, decide_true, Bool.true_and, hc]⟩

/-- Check the family and its complete positional constructor correspondence. -/
def family (objects : List VObject) (source target : VInductiveType) (c : FamilyCertificate) : Bool :=
  header objects source.toVConstVal target.toVConstVal c.1 &&
    PairedCertificates.check header objects source.ctors target.ctors c.2

theorem family_sound {objects : List VObject} {source target : VInductiveType} {c : FamilyCertificate}
    (h : family objects source target c = true) : Family (environment objects) source target := by
  obtain ⟨hh, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨header_sound hh, PairedCertificates.sound (fun _ _ _ => header_sound) hc⟩

theorem family_complete {objects : List VObject} {source target : VInductiveType}
    (h : Family (environment objects) source target) : ∃ c, family objects source target c = true := by
  obtain ⟨c, hc⟩ := header_complete h.header
  obtain ⟨cs, hcs⟩ := PairedCertificates.complete (fun _ _ => header_complete) h.constructors
  exact ⟨(c, cs), by simp only [family, hc, hcs, Bool.and_self]⟩

/-- Check all metadata and all positions, in one explicitly supplied environment. -/
def check (objects : List VObject) (source target : VInductDecl) (c : Certificate) : Bool :=
  decide (target.uvars = source.uvars ∧ target.nparams = source.nparams) &&
    PairedCertificates.check family objects source.types target.types c

theorem check_sound {objects : List VObject} {source target : VInductDecl} {c : Certificate}
    (h : check objects source target c = true) : Conversion (environment objects) source target := by
  obtain ⟨hm, hf⟩ := Bool.and_eq_true_iff.mp h
  have hm : target.uvars = source.uvars ∧ target.nparams = source.nparams := of_decide_eq_true hm
  exact ⟨hm.1, hm.2, PairedCertificates.sound (fun _ _ _ => family_sound) hf⟩

theorem check_complete {objects : List VObject} {source target : VInductDecl}
    (h : Conversion (environment objects) source target) : ∃ c, check objects source target c = true := by
  obtain ⟨cs, hcs⟩ := PairedCertificates.complete (fun _ _ => family_complete) h.families
  exact ⟨cs, by simp only [check, h.universes, h.parameters, and_self, decide_true, Bool.true_and, hcs]⟩

theorem check_iff (objects : List VObject) (source target : VInductDecl) :
    (∃ c, check objects source target c = true) ↔ Conversion (environment objects) source target :=
  ⟨fun ⟨_, h⟩ => check_sound h, check_complete⟩

end VibeMath.Research.InductiveConversionCertificates
