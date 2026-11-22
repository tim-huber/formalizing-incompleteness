import Research.InductiveIndexCoverage
import Research.InductiveAssembly

/-! Generated recursor typing from ordinary index obligations, for arbitrary
abstract environments. Numerical traces are only an effective presentation of
these premises, not part of the semantic declaration rule.
-/

open Lean4Lean

namespace VibeMath.Research

theorem DependentArguments.Typed.mono {env env' : VEnv} {U : Nat} {Γ ds args : List VExpr}
    (h : DependentArguments.Typed env U Γ ds args) (he : env ≤ env') :
    DependentArguments.Typed env' U Γ ds args := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (ha.mono he) ih

namespace InductiveGeneratedCertificates

open DependentTelescope MutualHeaders MutualEquations InductiveSourceParser InductiveRecursorInputs

theorem HeaderObligations.inputs {env : VEnv} {d : VInductDecl} {b : Block} {large : Bool}
    (h : HeaderObligations env d.uvars large b) (henv : env.Ordered)
    (hp : parse d = some b) (hs : HeadersPresent env d) :
    ∀ c ∈ InductiveRecursorInputs.constructors d.uvars large b,
      c.IndexInputs env (universes d.uvars large) (context [] (parameters d.uvars large b))
        (families (entries d.uvars large b)) (elimination large) := by
  intro c hc f p hf hplan
  obtain ⟨rs, hr, ht⟩ := h.2 c hc
  simp only [headerRequests, hf, hplan, Option.bind_some, Option.map_some] at hr
  cases hr
  exact ⟨constructors_typed henv hp hs large c hc f (List.mem_of_getElem? hf),
    (MutualIndexCertificates.requests_iff ..).mp ht⟩

theorem EquationObligations.inputs {env : VEnv} {d : VInductDecl} {b : Block} {large : Bool}
    {types : List VExpr} (h : EquationObligations env d.uvars large b types) (henv : env.Ordered)
    (hp : parse d = some b) (hs : HeadersPresent env d) :
    ∀ c ∈ InductiveRecursorInputs.constructors d.uvars large b,
      ConstructorIndexInputs env (universes d.uvars large) (context [] (parameters d.uvars large b))
        (entries d.uvars large b) (elimination large) types c := by
  intro c hc f p hf hplan
  obtain ⟨rs, hr, ht⟩ := h c hc
  simp only [equationRequests, hf, hplan, Option.bind_some, Option.map_some] at hr
  cases hr
  exact ⟨constructors_typed henv hp hs large c hc f (List.mem_of_getElem? hf),
    (MutualIndexCertificates.requests_iff ..).mp ht⟩

theorem HeaderObligations.mono {env env' : VEnv} {U : Nat} {large : Bool} {b : Block}
    (h : HeaderObligations env U large b) (he : env ≤ env') : HeaderObligations env' U large b := by
  refine ⟨h.1, ?_⟩
  intro c hc
  obtain ⟨rs, hr, ht⟩ := h.2 c hc
  exact ⟨rs, hr, fun r hm => (ht r hm).mono he⟩

theorem HeaderObligations.headers_wf {env : VEnv} {d : VInductDecl} {b : Block} {large : Bool}
    {types : List VExpr} (h : HeaderObligations env d.uvars large b) (henv : env.Ordered)
    (hp : parse d = some b) (hs : HeadersPresent env d)
    (ht : minors (families (entries d.uvars large b)) (InductiveRecursorInputs.constructors d.uvars large b) = some types) :
    ∀ header ∈ recursorHeaders (entries d.uvars large b) (elimination large) types
      (parameters d.uvars large b) (universes d.uvars large), header.2.WF env :=
  recursorHeaders_wf henv _ _ _ (parameters_wf henv hp hs large) (elimination_wf ..)
    h.1 (families_typed henv hp hs large) (h.inputs henv hp hs) ht

theorem EquationObligations.equations_wf {base env : VEnv} {d : VInductDecl} {b : Block}
    {large : Bool} {types : List VExpr} {eqs : List VDefEq}
    (h : EquationObligations env d.uvars large b types) (hh : HeaderObligations env d.uvars large b)
    (henv : env.Ordered) (hp : parse d = some b) (hs : HeadersPresent env d)
    (ht : minors (families (entries d.uvars large b)) (InductiveRecursorInputs.constructors d.uvars large b) = some types)
    (hi : GeneratedPackage.addHeaders base
      (recursorHeaders (entries d.uvars large b) (elimination large) types
        (parameters d.uvars large b) (universes d.uvars large)) = some env)
    (hg : MutualEquations.generate (entries d.uvars large b) (elimination large)
      (InductiveRecursorInputs.constructors d.uvars large b) (parameters d.uvars large b)
      (universes d.uvars large) = some eqs) : ∀ eqn ∈ eqs, eqn.WF env :=
  generate_typed_of_insert henv _ _ _ _ _ (parameters_wf henv hp hs large) (elimination_wf ..)
    hh.1 (families_typed henv hp hs large) (hh.inputs henv hp hs) (h.inputs henv hp hs)
    (canonical hp large) ht hi hg

end InductiveGeneratedCertificates

end VibeMath.Research
