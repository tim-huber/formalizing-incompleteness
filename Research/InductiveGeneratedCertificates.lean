import Research.InductiveRecursorInputs
import Research.MutualIndexCertificates

/-! Type generated recursor packages from parsed source declarations and finite
index certificates. No generated header, equation, or per-call typing is assumed.
This assembles typing evidence; safe declaration admission additionally requires
the complete universe/elimination and source-admission checks.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveGeneratedCertificates

open DependentTelescope MutualHeaders MutualEquations InductiveSourceParser
open InductiveRecursorInputs FiniteCertificates

/-- Check indices for the actual target and parsed header-stage plan of one constructor. -/
def headerConstructor (objects : List VObject) (U : Nat) (Γ : List VExpr) (fs : List Indexed)
    (v : VLevel) (c : MutualHeaders.Constructor) (code : Nat) : Bool :=
  ((fs[c.familyIndex]?).bind fun f => (planFor fs c f).map fun p =>
    MutualIndexCertificates.headerCheck objects U Γ fs v p f code).getD false

/-- Check every header-stage plan and reject repeated family names. -/
def headerChecks (objects : List VObject) (U : Nat) (large : Bool) (b : Block) (code : Nat) : Bool :=
  let es := entries U large b
  let fs := families es
  decide ((fs.map Indexed.name).Nodup) &&
    (InductiveRecursorInputs.constructors U large b).all
      (fun c => headerConstructor objects (universes U large) (context [] (parameters U large b)) fs
        (elimination large) c code)

/-- Check indices for the actual final equation-stage plan of one constructor. -/
def equationConstructor (objects : List VObject) (U : Nat) (Γ : List VExpr) (es : List Entry)
    (v : VLevel) (types : List VExpr) (c : MutualHeaders.Constructor) (code : Nat) : Bool :=
  let fs := families es
  ((fs[c.familyIndex]?).bind fun f => (plan es v types c f).map fun p =>
    MutualIndexCertificates.equationCheck objects U Γ es v types p f code).getD false

/-- Check every equation-stage plan with a finite numerical trace. -/
def equationChecks (objects : List VObject) (U : Nat) (large : Bool) (b : Block)
    (types : List VExpr) (code : Nat) : Bool :=
  (InductiveRecursorInputs.constructors U large b).all fun c =>
    equationConstructor objects (universes U large) (context [] (parameters U large b))
      (entries U large b) (elimination large) types c code

theorem headerChecks_nodup {objects : List VObject} {U : Nat} {large : Bool} {b : Block} {code : Nat}
    (h : headerChecks objects U large b code = true) :
    ((families (entries U large b)).map Indexed.name).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- Exact source lookups and accepted numerical requests supply every header input. -/
theorem headerInputs {objects : List VObject} {d : VInductDecl} {b : Block} {large : Bool} {code : Nat}
    (henv : (environment objects).Ordered) (hp : parse d = some b)
    (hs : HeadersPresent (environment objects) d) (h : headerChecks objects d.uvars large b code = true) :
    ∀ c ∈ InductiveRecursorInputs.constructors d.uvars large b,
      c.IndexInputs (environment objects) (universes d.uvars large)
        (context [] (parameters d.uvars large b)) (families (entries d.uvars large b)) (elimination large) := by
  intro c hc f p hf hplan
  have hcheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c hc
  change headerConstructor objects (universes d.uvars large) (context [] (parameters d.uvars large b))
    (families (entries d.uvars large b)) (elimination large) c code = true at hcheck
  simp only [headerConstructor, hf, hplan, Option.bind_some, Option.map_some, Option.getD_some] at hcheck
  exact ⟨constructors_typed henv hp hs large c hc f (List.mem_of_getElem? hf),
    MutualIndexCertificates.header_sound hcheck⟩

/-- The equation-stage ordinary inputs are also derived from the actual finite certificates. -/
theorem equationInputs {objects : List VObject} {d : VInductDecl} {b : Block} {large : Bool}
    {types : List VExpr} {code : Nat} (henv : (environment objects).Ordered) (hp : parse d = some b)
    (hs : HeadersPresent (environment objects) d)
    (h : equationChecks objects d.uvars large b types code = true) :
    ∀ c ∈ InductiveRecursorInputs.constructors d.uvars large b,
      ConstructorIndexInputs (environment objects) (universes d.uvars large)
        (context [] (parameters d.uvars large b)) (entries d.uvars large b) (elimination large) types c := by
  intro c hc f p hf hplan
  have hcheck := List.all_eq_true.mp h c hc
  simp only [equationConstructor, hf, hplan, Option.bind_some, Option.map_some, Option.getD_some] at hcheck
  exact ⟨constructors_typed henv hp hs large c hc f (List.mem_of_getElem? hf),
    MutualIndexCertificates.equation_sound hcheck⟩

/-- All generated recursor headers are typed from source declarations and numerical index certificates. -/
theorem headers_wf {objects : List VObject} {d : VInductDecl} {b : Block} {large : Bool}
    {types : List VExpr} {code : Nat} (henv : (environment objects).Ordered) (hp : parse d = some b)
    (hs : HeadersPresent (environment objects) d)
    (hcheck : headerChecks objects d.uvars large b code = true)
    (ht : minors (families (entries d.uvars large b)) (InductiveRecursorInputs.constructors d.uvars large b) = some types) :
    ∀ h ∈ recursorHeaders (entries d.uvars large b) (elimination large) types
      (parameters d.uvars large b) (universes d.uvars large), h.2.WF (environment objects) :=
  recursorHeaders_wf henv _ _ _ (parameters_wf henv hp hs large) (elimination_wf ..)
    (headerChecks_nodup hcheck) (families_typed henv hp hs large) (headerInputs henv hp hs hcheck) ht

/-- Closed generated equations need only finite source/index evidence and actual header insertion.
Elimination permission and safe source insertion remain separate admission obligations. -/
theorem equations_wf {base : VEnv} {objects : List VObject} {d : VInductDecl} {b : Block}
    {large : Bool} {types : List VExpr} {headerCode equationCode : Nat} {eqs : List VDefEq}
    (henv : (environment objects).Ordered) (hp : parse d = some b) (hs : HeadersPresent (environment objects) d)
    (hh : headerChecks objects d.uvars large b headerCode = true)
    (hc : equationChecks objects d.uvars large b types equationCode = true)
    (ht : minors (families (entries d.uvars large b)) (InductiveRecursorInputs.constructors d.uvars large b) = some types)
    (hi : GeneratedPackage.addHeaders base
      (recursorHeaders (entries d.uvars large b) (elimination large) types
        (parameters d.uvars large b) (universes d.uvars large)) = some (environment objects))
    (hg : MutualEquations.generate (entries d.uvars large b) (elimination large)
      (InductiveRecursorInputs.constructors d.uvars large b) (parameters d.uvars large b)
      (universes d.uvars large) = some eqs) : ∀ eqn ∈ eqs, eqn.WF (environment objects) :=
  generate_typed_of_insert henv _ _ _ _ _ (parameters_wf henv hp hs large) (elimination_wf ..)
    (headerChecks_nodup hh) (families_typed henv hp hs large) (headerInputs henv hp hs hh)
    (equationInputs henv hp hs hc) (canonical hp large) ht hi hg

end VibeMath.Research.InductiveGeneratedCertificates
