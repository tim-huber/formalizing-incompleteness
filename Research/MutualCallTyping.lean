import Research.MutualEquationTyping
import Research.RecursiveCallOrigins
import Research.MutualHeaderIndexTyping

/-! Derive recursive-call interfaces from their source families and installed headers.
Only the index expressions' ordinary typing remains a per-call obligation.
-/

open Lean4Lean

namespace VibeMath.Research.MutualEquations

open MutualHeaders DependentTelescope DependentArguments DependentMinors

/-- Ordinary typing of each recursive field's extracted indices against its actual family. -/
def CallIndices (env : VEnv) (U : Nat) (Γ : List VExpr) (entries : List Entry)
    (v : VLevel) (types : List VExpr) (p : Plan) : Prop :=
  ∀ call ∈ p.calls, ∀ f ∈ families entries,
    call.family = (f.signature ((families entries).length + types.length)).expr.liftN p.domains.length →
    Typed env U (context (context (context Γ (prefixDomains (families entries) v types)) p.domains)
      call.argument.domains)
      (DependentTelescope.lift call.argument.domains.length 0
        (DependentTelescope.lift p.domains.length 0
          (DependentTelescope.lift ((families entries).length + types.length) 0 f.indices))) call.argument.indices

/-- Every generated call has the selected typed motive and recursor; no per-call
motive or recursor judgment is assumed. -/
theorem call_interfaces {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (types : List VExpr)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hr : RecursorsTyped env U Γ entries v types)
    {c : MutualHeaders.Constructor} {target : Indexed} {p : Plan}
    (hp : plan entries v types c target = some p)
    (hi : CallIndices env U Γ entries v types p) :
    ∀ call ∈ p.calls, DependentConstructorPlans.CallInterface env U
      (context (context Γ (prefixDomains (families entries) v types)) p.domains) call := by
  intro call hcall
  obtain ⟨g, hg, hfamily, hmotive, hrecursor⟩ :=
    DependentConstructorPlans.generated_calls_origin (FiniteConstructorPlans.generate_sound hp).1 hcall
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨entry, he, hef⟩ := List.mem_map.mp hf
  rcases entry with ⟨f', r⟩
  change f' = f at hef
  subst f'
  have hm : env.HasType U (context Γ (prefixDomains (families entries) v types))
      (FiniteConstructorPlans.motive (interfaces entries v types) f.name)
      (motiveType (DependentTelescope.lift ((families entries).length + types.length) 0 f.indices)
        (f.signature ((families entries).length + types.length)).expr v) := by
    rw [interfaces_motive]
    exact bound_motive_typed henv Γ (families entries) v types hn hf
  have hrec := interfaces_recursor_typed henv entries v types hn he (hr (f, r) he)
  refine ⟨DependentTelescope.lift p.domains.length 0
    (DependentTelescope.lift ((families entries).length + types.length) 0 f.indices),
    v, hi call hcall f hf hfamily, ?_, ?_⟩
  · rw [hmotive, hfamily]
    exact weaken_motive henv hm p.domains
  · rw [hrecursor, hfamily, hmotive]
    exact weaken_recursor henv hrec p.domains

/-- The complete frontend needs source constructor and ordinary index typing only,
in addition to the independently installed generated recursor headers. -/
def ConstructorIndexInputs (env : VEnv) (U : Nat) (Γ : List VExpr) (entries : List Entry)
    (v : VLevel) (types : List VExpr) (c : MutualHeaders.Constructor) : Prop :=
  ∀ f p, (families entries)[c.familyIndex]? = some f → plan entries v types c f = some p →
    env.HasType U Γ (c.term f 0) c.type ∧
    Typed env U (context (context Γ (prefixDomains (families entries) v types)) p.domains)
      (DependentTelescope.lift p.domains.length 0
        (DependentTelescope.lift ((families entries).length + types.length) 0 f.indices)) p.resultIndices ∧
    CallIndices env U Γ entries v types p

theorem ConstructorIndexInputs.toInputs {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) {entries : List Entry} {v : VLevel} {types : List VExpr}
    (hn : ((families entries).map Indexed.name).Nodup)
    (hr : RecursorsTyped env U Γ entries v types) {c : MutualHeaders.Constructor}
    (hc : ConstructorIndexInputs env U Γ entries v types c) :
    ConstructorInputs env U Γ entries v types c := by
  intro f p hf hp
  obtain ⟨hctor, hindices, hcall⟩ := hc f p hf hp
  exact ⟨hctor, hindices, call_interfaces henv entries v types hn hr hp hcall⟩

/-- The complete finite generator emits well-formed equations from source/index
typing and installed generated headers. All motive, branch, and recursive-call
interfaces are derived; no generated equation-typing premise is present. -/
theorem generate_typed_from_indices {env : VEnv} {U : Nat} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (cs : List MutualHeaders.Constructor)
    (parameters : List VExpr) (hw : WellFormed env U [] parameters) (hv : v.WF U)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hf : ∀ f ∈ families entries, f.family.Typed env U (context [] parameters))
    (hh : ∀ c ∈ cs, c.IndexInputs env U (context [] parameters) (families entries) v)
    (hr : ∀ types, minors (families entries) cs = some types →
      RecursorsTyped env U (context [] parameters) entries v types)
    (hc : ∀ types, minors (families entries) cs = some types →
      ∀ c ∈ cs, ConstructorIndexInputs env U (context [] parameters) entries v types c)
    {eqs : List VDefEq} (h : generate entries v cs parameters U = some eqs) :
    ∀ eqn ∈ eqs, eqn.WF env :=
  generate_typed henv entries v cs parameters hw hv hn hf
    (fun c hmem => (hh c hmem).obligations henv hn) hr
    (fun types ht c hmem => (hc types ht c hmem).toInputs henv hn (hr types ht)) h

end VibeMath.Research.MutualEquations
