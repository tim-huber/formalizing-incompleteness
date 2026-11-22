import Research.MutualBranchTyping

/-! Type the complete finite equation frontend, deriving actual branch and
recursor selection. Source/index/call-interface obligations remain explicit;
no generated equation, branch, or recursive-call term typing is a premise.
-/

open Lean4Lean

namespace VibeMath.Research.MutualEquations

open MutualHeaders DependentTelescope DependentArguments DependentMinors

/-- Each declared recursor, applied to shared parameters, has its generated header. -/
def RecursorsTyped (env : VEnv) (U : Nat) (Γ : List VExpr) (entries : List Entry)
    (v : VLevel) (types : List VExpr) : Prop :=
  ∀ entry ∈ entries, env.HasType U Γ (entry.2.term entry.1)
    (header (families entries) v entry.1 types)

/-- Source constructor and ordinary indexed-interface obligations for its parsed plan.
The branch variable and selected main recursor are justified separately from the header. -/
def ConstructorInputs (env : VEnv) (U : Nat) (Γ : List VExpr) (entries : List Entry)
    (v : VLevel) (types : List VExpr) (c : MutualHeaders.Constructor) : Prop :=
  ∀ f p, (families entries)[c.familyIndex]? = some f → plan entries v types c f = some p →
    env.HasType U Γ (c.term f 0) c.type ∧
    Typed env U (context (context Γ (prefixDomains (families entries) v types)) p.domains)
      (DependentTelescope.lift p.domains.length 0
        (DependentTelescope.lift ((families entries).length + types.length) 0 f.indices)) p.resultIndices ∧
    ∀ call ∈ p.calls, DependentConstructorPlans.CallInterface env U
      (context (context Γ (prefixDomains (families entries) v types)) p.domains) call

/-- The complete one-constructor frontend derives both computation-side typings. -/
theorem equation_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (types : List VExpr)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hΓ : OnCtx (context Γ (prefixDomains (families entries) v types)) (env.IsType U))
    (hr : RecursorsTyped env U Γ entries v types)
    (first rest : List MutualHeaders.Constructor) (c : MutualHeaders.Constructor)
    (ht : minors (families entries) (first ++ c :: rest) = some types)
    (hc : ConstructorInputs env U Γ entries v types c)
    {body : GeneratedEquations.Body} (h : equation entries v types c rest.length = some body) :
    body.Typed env U (context Γ (prefixDomains (families entries) v types)) := by
  obtain ⟨f, hf, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, heq⟩ := Option.bind_eq_some_iff.mp htail
  cases heq
  obtain ⟨hctor, hindices, hcalls⟩ := hc f p hf hp
  obtain ⟨entry, he, hef⟩ := List.mem_map.mp (List.mem_of_getElem? hf)
  rcases entry with ⟨g, r⟩
  change g = f at hef
  subst g
  have hrec := interfaces_recursor_typed henv entries v types hn he (hr (f, r) he)
  have hbranch := branch_typed (env := env) (U := U) Γ first rest c ht hf hp
  have hctor' : env.HasType U (context Γ (prefixDomains (families entries) v types))
      (c.term f ((families entries).length + types.length))
      (c.type.liftN ((families entries).length + types.length)) := by
    simpa only [prefixDomains_length, ← MutualHeaders.Constructor.term_lift] using
      weaken henv hctor (prefixDomains (families entries) v types)
  exact DependentConstructorPlans.generated_equation_typed
    (FiniteConstructorPlans.generate_sound hp).1 henv hΓ hctor' hindices hbranch hrec hcalls

/-- Every body in a generated constructor suffix is typed in the common complete prefix. -/
theorem bodies_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (types : List VExpr)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hΓ : OnCtx (context Γ (prefixDomains (families entries) v types)) (env.IsType U))
    (hr : RecursorsTyped env U Γ entries v types)
    (first cs : List MutualHeaders.Constructor)
    (ht : minors (families entries) (first ++ cs) = some types)
    (hc : ∀ c ∈ cs, ConstructorInputs env U Γ entries v types c)
    {bs : List GeneratedEquations.Body} (h : bodies entries v types cs = some bs) :
    ∀ b ∈ bs, b.Typed env U (context Γ (prefixDomains (families entries) v types)) := by
  induction cs generalizing first bs with
  | nil => cases h; simp
  | cons c cs ih =>
    obtain ⟨body, hbody, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, heq⟩ := Option.bind_eq_some_iff.mp htail
    cases heq
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact equation_typed henv entries v types hn hΓ hr first cs c ht
        (hc c (List.mem_cons_self ..)) hbody
    · exact ih (first ++ [c]) (by simpa only [List.append_assoc, List.singleton_append] using ht)
        (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hrest b hb

/-- All fully closed generated equations are well-formed from source obligations
and the installed generated headers. No arbitrary equation is admitted by this theorem. -/
theorem generate_typed {env : VEnv} {U : Nat} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (cs : List MutualHeaders.Constructor)
    (parameters : List VExpr) (hw : WellFormed env U [] parameters) (hv : v.WF U)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hf : ∀ f ∈ families entries, f.family.Typed env U (context [] parameters))
    (hh : ∀ c ∈ cs, c.Obligations env U (context [] parameters) (families entries) v)
    (hr : ∀ types, minors (families entries) cs = some types →
      RecursorsTyped env U (context [] parameters) entries v types)
    (hc : ∀ types, minors (families entries) cs = some types →
      ∀ c ∈ cs, ConstructorInputs env U (context [] parameters) entries v types c)
    {eqs : List VDefEq} (h : generate entries v cs parameters U = some eqs) :
    ∀ eqn ∈ eqs, eqn.WF env := by
  obtain ⟨types, ht, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hbs, heq⟩ := Option.bind_eq_some_iff.mp htail
  cases heq
  have hΓ : OnCtx (context [] parameters) (env.IsType U) := hw.onCtx trivial
  have hp := generatePrefix_wellFormed henv hΓ (families entries) v hv hn hf hh
    (show generatePrefix (families entries) v cs = some (prefixDomains (families entries) v types) by
      simp only [generatePrefix, ht, Option.map_some])
  have hb := bodies_typed henv entries v types hn (hp.onCtx hΓ) (hr types ht) [] cs ht (hc types ht) hbs
  intro eqn heqn
  obtain ⟨b, hmem, rfl⟩ := List.mem_map.mp heqn
  have hclosed := body_typed hw (body_typed hp (hb b hmem))
  simpa only [close, lambdas_append, foralls_append, GeneratedEquations.Body.Typed, VDefEq.WF] using hclosed

end VibeMath.Research.MutualEquations
