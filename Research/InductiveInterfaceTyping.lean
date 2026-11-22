import Research.InductiveTypedSources
import Research.InductiveObligationTyping

/-! Complete generated recursor typing from displayed source interfaces.
These theorems permit checked type conversions at the source boundary; stored
header equality is not required. They introduce no new admission constructor. -/

open Lean4Lean

namespace VibeMath.Research

open DependentTelescope MutualHeaders MutualEquations InductiveSourceParser

namespace InductiveRecursorInputs

theorem parameters_interfaces {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersTyped env d) (large : Bool) :
    WellFormed env (universes d.uvars large) [] (parameters d.uvars large b) :=
  (parse_parameters_interfaces henv h hh).instL (levels_wf d.uvars large)

theorem families_interfaces {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersTyped env d) (large : Bool) :
    ∀ f ∈ families (entries d.uvars large b),
      f.family.Typed env (universes d.uvars large) (context [] (parameters d.uvars large b)) := by
  intro f hf
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  simpa only [parameters, context_levels, List.map_nil] using
    Indexed.typed_instL (levels_wf d.uvars large) (parse_families_interfaces henv h hh g hg)

theorem constructors_interfaces {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersTyped env d) (large : Bool) :
    ∀ c ∈ constructors d.uvars large b, ∀ f ∈ families (entries d.uvars large b),
      env.HasType (universes d.uvars large) (context [] (parameters d.uvars large b)) (c.term f 0) c.type := by
  intro c hc f hf
  obtain ⟨src, hs, rfl⟩ := List.mem_map.mp hc
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  have ht := (parse_constructors_interfaces henv h hh src hs g hg).instL (levels_wf d.uvars large)
  simpa only [parameters, context_levels, List.map_nil, ← Constructor.term0_instL, Constructor.instL] using ht

end InductiveRecursorInputs

namespace InductiveGeneratedCertificates

open InductiveRecursorInputs

theorem HeaderObligations.interface_inputs {env : VEnv} {d : VInductDecl} {b : Block} {large : Bool}
    (h : HeaderObligations env d.uvars large b) (henv : env.Ordered)
    (hp : parse d = some b) (hs : HeadersTyped env d) :
    ∀ c ∈ InductiveRecursorInputs.constructors d.uvars large b,
      c.IndexInputs env (universes d.uvars large) (context [] (parameters d.uvars large b))
        (families (entries d.uvars large b)) (elimination large) := by
  intro c hc f p hf hplan
  obtain ⟨rs, hr, ht⟩ := h.2 c hc
  simp only [headerRequests, hf, hplan, Option.bind_some, Option.map_some] at hr
  cases hr
  exact ⟨constructors_interfaces henv hp hs large c hc f (List.mem_of_getElem? hf),
    (MutualIndexCertificates.requests_iff ..).mp ht⟩

theorem EquationObligations.interface_inputs {env : VEnv} {d : VInductDecl} {b : Block} {large : Bool}
    {types : List VExpr} (h : EquationObligations env d.uvars large b types) (henv : env.Ordered)
    (hp : parse d = some b) (hs : HeadersTyped env d) :
    ∀ c ∈ InductiveRecursorInputs.constructors d.uvars large b,
      ConstructorIndexInputs env (universes d.uvars large) (context [] (parameters d.uvars large b))
        (entries d.uvars large b) (elimination large) types c := by
  intro c hc f p hf hplan
  obtain ⟨rs, hr, ht⟩ := h c hc
  simp only [equationRequests, hf, hplan, Option.bind_some, Option.map_some] at hr
  cases hr
  exact ⟨constructors_interfaces henv hp hs large c hc f (List.mem_of_getElem? hf),
    (MutualIndexCertificates.requests_iff ..).mp ht⟩

/-- All generated recursor headers are typed from the displayed interfaces and actual index requests. -/
theorem HeaderObligations.interface_headers_wf {env : VEnv} {d : VInductDecl} {b : Block} {large : Bool}
    {types : List VExpr} (h : HeaderObligations env d.uvars large b) (henv : env.Ordered)
    (hp : parse d = some b) (hs : HeadersTyped env d)
    (ht : minors (families (entries d.uvars large b)) (InductiveRecursorInputs.constructors d.uvars large b) = some types) :
    ∀ header ∈ recursorHeaders (entries d.uvars large b) (elimination large) types
      (parameters d.uvars large b) (universes d.uvars large), header.2.WF env :=
  recursorHeaders_wf henv _ _ _ (parameters_interfaces henv hp hs large) (elimination_wf ..)
    h.1 (families_interfaces henv hp hs large) (h.interface_inputs henv hp hs) ht

/-- Every exact generated equation is typed after actual insertion of the converted-source recursors. -/
theorem EquationObligations.interface_equations_wf {base env : VEnv} {d : VInductDecl} {b : Block}
    {large : Bool} {types : List VExpr} {eqs : List VDefEq}
    (h : EquationObligations env d.uvars large b types) (hh : HeaderObligations env d.uvars large b)
    (henv : env.Ordered) (hp : parse d = some b) (hs : HeadersTyped env d)
    (ht : minors (families (entries d.uvars large b)) (InductiveRecursorInputs.constructors d.uvars large b) = some types)
    (hi : GeneratedPackage.addHeaders base
      (recursorHeaders (entries d.uvars large b) (elimination large) types
        (parameters d.uvars large b) (universes d.uvars large)) = some env)
    (hg : MutualEquations.generate (entries d.uvars large b) (elimination large)
      (InductiveRecursorInputs.constructors d.uvars large b) (parameters d.uvars large b)
      (universes d.uvars large) = some eqs) : ∀ eqn ∈ eqs, eqn.WF env :=
  generate_typed_of_insert henv _ _ _ _ _ (parameters_interfaces henv hp hs large) (elimination_wf ..)
    hh.1 (families_interfaces henv hp hs large) (hh.interface_inputs henv hp hs)
    (h.interface_inputs henv hp hs) (canonical hp large) ht hi hg

end InductiveGeneratedCertificates

end VibeMath.Research
