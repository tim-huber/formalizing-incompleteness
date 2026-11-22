import Research.HeaderCertificates
import Research.InductiveSourceFacts

/-! Check and insert the actual original family and constructor headers.
Family types are certified before any new family is inserted. Constructor types
are then certified with all families available and before any constructor is
inserted. No generated recursor or equation is present during these checks.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceHeaders

open FiniteCertificates GeneratedPackage InductiveSourceParser

/-- Original family names, universe counts, and complete types in source order. -/
def families (d : VInductDecl) : List (Lean.Name × VConstant) :=
  d.types.map fun src => (src.name, src.toVConstant)

/-- Original constructor headers, grouped by family and then flattened in source order. -/
def constructors (d : VInductDecl) : List (Lean.Name × VConstant) :=
  d.types.flatMap fun src => src.ctors.map fun ctor => (ctor.name, ctor.toVConstant)

/-- Separate certificates for the two chronological source phases. -/
abbrev Certificate := List HeaderCertificates.Certificate × List HeaderCertificates.Certificate

/-- Verify the families first, then verify the constructors in the resulting family environment. -/
def add (objects : List VObject) (d : VInductDecl) (c : Certificate) : Option (List VObject) := do
  let familyObjects ← HeaderCertificates.add objects (families d) c.1
  HeaderCertificates.add familyObjects (constructors d) c.2

theorem phases {objects objects' : List VObject} {d : VInductDecl} {c : Certificate}
    (h : add objects d c = some objects') :
    ∃ familyObjects,
      HeaderCertificates.add objects (families d) c.1 = some familyObjects ∧
      HeaderCertificates.add familyObjects (constructors d) c.2 = some objects' :=
  Option.bind_eq_some_iff.mp h

/-- Both checked phases produce one chronological source-header typing derivation. -/
theorem typed {objects objects' : List VObject} {d : VInductDecl} {c : Certificate}
    (h : add objects d c = some objects') :
    TypedHeaders (environment objects) (families d ++ constructors d) (environment objects') := by
  obtain ⟨middle, hf, hc⟩ := phases h
  exact (HeaderCertificates.add_sound hf).append (HeaderCertificates.add_sound hc)

/-- Every exact original source header is available for subsequent generator typing. -/
theorem present {objects objects' : List VObject} {d : VInductDecl} {c : Certificate}
    (h : add objects d c = some objects') : HeadersPresent (environment objects') d := by
  have hl := addHeaders_lookup (typed h).add
  constructor
  · intro src hs
    exact hl (src.name, src.toVConstant)
      (List.mem_append_left _ (List.mem_map.mpr ⟨src, hs, rfl⟩))
  · intro src hs ctor hc
    exact hl (ctor.name, ctor.toVConstant)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨src, hs, List.mem_map.mpr ⟨ctor, hc, rfl⟩⟩))

/-- Successful source checking preserves environment ordering. -/
theorem ordered {objects objects' : List VObject} {d : VInductDecl} {c : Certificate}
    (h : add objects d c = some objects') (henv : (environment objects).Ordered) :
    (environment objects').Ordered := (typed h).ordered henv

theorem monotone {objects objects' : List VObject} {d : VInductDecl} {c : Certificate}
    (h : add objects d c = some objects') : environment objects ≤ environment objects' :=
  addHeaders_monotone (typed h).add

/-- The source certificates cover every fresh batch whose family and constructor types
are well-formed in their respective preceding environments. -/
theorem complete {objects familyObjects objects' : List VObject} {d : VInductDecl}
    (hf : ∀ entry ∈ families d, entry.2.WF (environment objects))
    (ha : addHeadersFinite objects (families d) = some familyObjects)
    (hc : ∀ entry ∈ constructors d, entry.2.WF (environment familyObjects))
    (hb : addHeadersFinite familyObjects (constructors d) = some objects') :
    ∃ c, add objects d c = some objects' := by
  obtain ⟨cf, hcf⟩ := HeaderCertificates.add_complete hf ha
  obtain ⟨cc, hcc⟩ := HeaderCertificates.add_complete hc hb
  exact ⟨(cf, cc), by simp [add, hcf, hcc]⟩

end VibeMath.Research.InductiveSourceHeaders
