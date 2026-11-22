import Research.InductivePreparation
import Research.InductiveGeneratedCertificates

/-! Assemble a checked normalized source block and its generated recursor package.
This finite update preserves ordering and derives the elimination flag from
certified source metadata. It is not yet a SafeAdmission rule or a theorem of
universal agreement with native declaration processing.
-/

open Lean4Lean

namespace VibeMath.Research

theorem InductiveSourceParser.HeadersPresent.mono {env env' : VEnv} {d : VInductDecl}
    (h : InductiveSourceParser.HeadersPresent env d) (he : env ≤ env') :
    InductiveSourceParser.HeadersPresent env' d :=
  ⟨fun src hs => he.constants (h.1 src hs), fun src hs ctor hc => he.constants (h.2 src hs ctor hc)⟩

namespace InductiveAssembly

open FiniteCertificates GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations

/-- Numerical traces for the generated header-stage and equation-stage index obligations. -/
abbrev IndexCertificate := Nat × Nat

/-- Generate and check all recursor headers, insert them, then check and insert their generated equations. -/
def finish (objects : List VObject) (U : Nat) (b : Block) (large : Bool) (c : IndexCertificate) :
    Option (List VObject) := do
  let types ← minors (families (entries U large b)) (InductiveRecursorInputs.constructors U large b)
  if headerChecks objects U large b c.1 then do
    let recursorObjects ← addHeadersFinite objects
      (recursorHeaders (entries U large b) (elimination large) types (parameters U large b) (universes U large))
    if headerChecks recursorObjects U large b c.1 && equationChecks recursorObjects U large b types c.2 then do
      let eqs ← MutualEquations.generate (entries U large b) (elimination large)
        (InductiveRecursorInputs.constructors U large b) (parameters U large b) (universes U large)
      return addEquationsFinite recursorObjects eqs
    else none
  else none

theorem finish_phases {objects objects' : List VObject} {U : Nat} {b : Block} {large : Bool} {c : IndexCertificate}
    (h : finish objects U b large c = some objects') :
    ∃ types recursorObjects eqs,
      minors (families (entries U large b)) (InductiveRecursorInputs.constructors U large b) = some types ∧
      headerChecks objects U large b c.1 = true ∧
      addHeadersFinite objects
        (recursorHeaders (entries U large b) (elimination large) types (parameters U large b) (universes U large)) = some recursorObjects ∧
      headerChecks recursorObjects U large b c.1 = true ∧ equationChecks recursorObjects U large b types c.2 = true ∧
      MutualEquations.generate (entries U large b) (elimination large)
        (InductiveRecursorInputs.constructors U large b) (parameters U large b) (universes U large) = some eqs ∧
      objects' = addEquationsFinite recursorObjects eqs := by
  obtain ⟨types, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  obtain ⟨recursorObjects, hi, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with checks
  obtain ⟨eqs, hg, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨hh, he⟩ := Bool.and_eq_true_iff.mp checks
  exact ⟨types, recursorObjects, eqs, ht, hc, hi, hh, he, hg, rfl⟩

/-- Every generated header and equation is typed at its actual insertion stage. -/
theorem finish_ordered {objects objects' : List VObject} {d : VInductDecl} {b : Block} {large : Bool}
    {c : IndexCertificate} (henv : (environment objects).Ordered) (hp : parse d = some b)
    (hs : HeadersPresent (environment objects) d) (h : finish objects d.uvars b large c = some objects') :
    (environment objects').Ordered := by
  obtain ⟨types, recursorObjects, eqs, ht, hc, hi, hh, he, hg, rfl⟩ := finish_phases h
  have hins : addHeaders (environment objects)
      (recursorHeaders (entries d.uvars large b) (elimination large) types
        (parameters d.uvars large b) (universes d.uvars large)) = some (environment recursorObjects) := by
    rw [← addHeadersFinite_correct, hi]
    rfl
  have htyped := addHeaders_typed (headers_wf henv hp hs hc ht) hins
  have hrec := htyped.ordered henv
  have hsource := hs.mono (addHeaders_monotone hins)
  have heqs := equations_wf hrec hp hsource hh he ht hins hg
  rw [addEquationsFinite_correct]
  exact addEquations_ordered hrec eqs heqs

theorem finish_monotone {objects objects' : List VObject} {U : Nat} {b : Block} {large : Bool}
    {c : IndexCertificate} (h : finish objects U b large c = some objects') : environment objects ≤ environment objects' := by
  obtain ⟨types, recursorObjects, eqs, _, _, hi, _, _, _, rfl⟩ := finish_phases h
  have hins : addHeaders (environment objects)
      (recursorHeaders (entries U large b) (elimination large) types (parameters U large b) (universes U large)) =
        some (environment recursorObjects) := by
    rw [← addHeadersFinite_correct, hi]
    rfl
  rw [addEquationsFinite_correct]
  exact VEnv.LE.trans (addHeaders_monotone hins) (addEquations_monotone ..)

/-- Checked source preparation and generated index traces. -/
abbrev Certificate := InductivePreparation.Certificate × IndexCertificate

/-- Preserve the computed permission metadata alongside the resulting finite environment. -/
abbrev Result := InductivePermissions.Metadata × List VObject

/-- The complete normalized finite update: no elimination flag or generated equation is supplied by the caller. -/
def assemble (objects : List VObject) (d : VInductDecl) (c : Certificate) : Option Result := do
  let p ← InductivePreparation.prepare objects d c.1
  let final ← finish p.2.2 d.uvars p.1 p.2.1.2.1 c.2
  return (p.2.1, final)

theorem assemble_phases {objects : List VObject} {d : VInductDecl} {c : Certificate} {r : Result}
    (h : assemble objects d c = some r) :
    ∃ p : InductivePreparation.Prepared, InductivePreparation.prepare objects d c.1 = some p ∧
      r.1 = p.2.1 ∧ finish p.2.2 d.uvars p.1 p.2.1.2.1 c.2 = some r.2 := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨final, hf, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨p, hp, rfl, hf⟩

/-- Successful complete normalized assembly preserves an ordered starting environment. -/
theorem ordered {objects : List VObject} {d : VInductDecl} {c : Certificate} {r : Result}
    (henv : (environment objects).Ordered) (h : assemble objects d c = some r) :
    (environment r.2).Ordered := by
  obtain ⟨p, hp, _, hf⟩ := assemble_phases h
  obtain ⟨hparse, hsource, hlook⟩ := InductivePreparation.sound henv hp
  exact finish_ordered hsource hparse hlook hf

/-- Assembly never removes or changes any earlier constant or equation. -/
theorem monotone {objects : List VObject} {d : VInductDecl} {c : Certificate} {r : Result}
    (h : assemble objects d c = some r) : environment objects ≤ environment r.2 := by
  obtain ⟨p, hp, _, hf⟩ := assemble_phases h
  exact VEnv.LE.trans (InductiveSourceHeaders.monotone (InductivePreparation.source_update hp)) (finish_monotone hf)

/-- Accepted large elimination is justified by certified field metadata in the family-only environment. -/
theorem permissions {objects : List VObject} {d : VInductDecl} {c : Certificate} {r : Result}
    (h : assemble objects d c = some r) :
    ∃ b : Block, ∃ familyObjects,
      parse d = some b ∧
      HeaderCertificates.add objects (InductiveSourceHeaders.families d) c.1.1.1 = some familyObjects ∧
      InductivePermissions.Validated (environment familyObjects) d.uvars b r.1 := by
  obtain ⟨p, hp, hr, _⟩ := assemble_phases h
  obtain ⟨familyObjects, hf, hm⟩ := InductivePreparation.permissions hp
  exact ⟨p.1, familyObjects, (InductivePreparation.phases hp).1, hf, hr ▸ hm⟩

end InductiveAssembly

end VibeMath.Research
