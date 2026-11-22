import Research.DependentConstructorPlans

/-! Typing for constructor plans extracted from actual syntax.
Field variables and function-domain well-formedness are derived from the
constructor, rather than supplied as assumptions about generated calls.
The remaining index and family-interface obligations are ordinary typing
judgments, suitable for separate finite certificates.
-/

open Lean4Lean

namespace VibeMath.Research.DependentTelescope

/-- A well-formed dependent telescope extends a well-formed surrounding context. -/
theorem WellFormed.onCtx {env : VEnv} {U : Nat} {Γ domains : List VExpr}
    (hw : WellFormed env U Γ domains) (hΓ : OnCtx Γ (env.IsType U)) :
    OnCtx (context Γ domains) (env.IsType U) := by
  induction domains generalizing Γ with
  | nil => exact hΓ
  | cons A rest ih => exact ih hw.2 ⟨hΓ, hw.1⟩

end VibeMath.Research.DependentTelescope

namespace VibeMath.Research.DependentConstructorPlans

open DependentTelescope DependentArguments DependentMinors RecursiveFieldSelection

/-- Only the motive and indices are needed to form a minor premise before recursors exist. -/
def MotiveInterface (env : VEnv) (U : Nat) (Γ : List VExpr) (c : Call) : Prop :=
  ∃ indices v,
    Typed env U (context Γ c.argument.domains)
      (DependentTelescope.lift c.argument.domains.length 0 indices) c.argument.indices ∧
    env.HasType U Γ c.motive (motiveType indices c.family v)

/-- The selected indexed interface and its actual argument typing.
The generated recursive-call expression and its field typing are not premises. -/
def CallInterface (env : VEnv) (U : Nat) (Γ : List VExpr) (c : Call) : Prop :=
  ∃ indices v,
    Typed env U (context Γ c.argument.domains)
      (DependentTelescope.lift c.argument.domains.length 0 indices) c.argument.indices ∧
    env.HasType U Γ c.motive (motiveType indices c.family v) ∧
    env.HasType U Γ c.recursor (recursorType indices c.family c.motive)

theorem CallInterface.motiveInterface {env : VEnv} {U : Nat} {Γ : List VExpr} {c : Call}
    (h : CallInterface env U Γ c) : MotiveInterface env U Γ c := by
  obtain ⟨indices, v, ha, hm, _⟩ := h
  exact ⟨indices, v, ha, hm⟩

/-- Parsed constructor fields discharge both actual-variable typing and the
well-formedness of the recursive field's entire dependent function telescope. -/
theorem calls_typed {names : List Lean.Name} {fs : List RecursiveFieldParser.Family}
    {domains : List VExpr} {rs : List (Option Selected)}
    (h : FieldsChecked names fs domains rs) {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) (hΓ : OnCtx Γ (env.IsType U)) (hw : WellFormed env U Γ domains)
    (motive recursor : Lean.Name → VExpr) {c : Call}
    (hc : c ∈ calls motive recursor domains.length rs)
    (hi : CallInterface env U (context Γ domains) c) : c.Typed env U (context Γ domains) := by
  have hf := calls_field_typed h env U Γ motive recursor hc
  have hfield := hf.isType henv (hw.onCtx hΓ)
  have hdomains := (foralls_inversion henv hfield).1
  obtain ⟨indices, v, hargs, hm, hr⟩ := hi
  exact ⟨indices, v, hdomains, hargs, hm, hr, hf⟩

/-- Every recursive call in a generated plan has the required typed interface,
with its field and dependent domains justified by the source constructor. -/
theorem generated_calls_typed {names : List Lean.Name} {fs : List RecursiveFieldParser.Family}
    {target : RecursiveFieldParser.Family} {motive recursor : Lean.Name → VExpr}
    {type : VExpr} {p : Plan} (hg : generate names fs target motive recursor type = some p)
    {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (hw : WellFormed env U Γ p.domains)
    (hi : ∀ c ∈ p.calls, CallInterface env U (context Γ p.domains) c) :
    ∀ c ∈ p.calls, c.Typed env U (context Γ p.domains) := by
  obtain ⟨_, _, rs, hs, heq⟩ := generate_sound hg
  intro c hc
  exact calls_typed hs henv hΓ hw motive recursor (heq ▸ hc) (hi c hc)

/-- Generated hypothesis typing uses the source fields and selected motives,
without assuming any recursor header or recursive-call typing. -/
theorem generated_hypotheses_typed {names : List Lean.Name} {fs : List RecursiveFieldParser.Family}
    {target : RecursiveFieldParser.Family} {motive recursor : Lean.Name → VExpr}
    {type : VExpr} {p : Plan} (hg : generate names fs target motive recursor type = some p)
    {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (hw : WellFormed env U Γ p.domains)
    (hi : ∀ c ∈ p.calls, MotiveInterface env U (context Γ p.domains) c) :
    ∀ c ∈ p.calls, c.MotiveTyped env U (context Γ p.domains) := by
  obtain ⟨_, _, rs, hs, heq⟩ := generate_sound hg
  intro c hc
  have hf := calls_field_typed hs env U Γ motive recursor (heq ▸ hc)
  have hfield := hf.isType henv (hw.onCtx hΓ)
  have hdomains := (foralls_inversion henv hfield).1
  obtain ⟨indices, v, ha, hm⟩ := hi c hc
  exact ⟨indices, v, hdomains, ha, hm, hf⟩

/-- Minor-premise typing for the plan extracted from the complete constructor type. -/
theorem generated_minor_typed {names : List Lean.Name} {fs : List RecursiveFieldParser.Family}
    {target : RecursiveFieldParser.Family} {motive recursor : Lean.Name → VExpr}
    {type : VExpr} {p : Plan} (hg : generate names fs target motive recursor type = some p)
    {env : VEnv} {U : Nat} {Γ indices : List VExpr} {v : VLevel} {ctor : VExpr}
    (henv : env.Ordered) (hΓ : OnCtx Γ (env.IsType U))
    (hc : env.HasType U Γ ctor type)
    (hindices : Typed env U (context Γ p.domains)
      (DependentTelescope.lift p.domains.length 0 indices) p.resultIndices)
    (hm : env.HasType U Γ (motive target.name) (motiveType indices target.expr v))
    (hi : ∀ c ∈ p.calls, MotiveInterface env U (context Γ p.domains) c) :
    env.IsType U Γ (p.minorType (motive target.name) ctor) := by
  have htype := (generate_sound hg).1
  have hc' : env.HasType U Γ ctor (p.constructorType target.expr) := htype ▸ hc
  have hw := (foralls_inversion henv (hc'.isType henv hΓ)).1
  exact p.minorType_typed henv hw hindices hm hc' (generated_hypotheses_typed hg henv hΓ hw hi)

/-- Both computation sides are typed for the plan parsed from the constructor.
Neither typing of a generated equation nor typing of its generated recursive-call
terms is assumed. The index and interface typing judgments remain explicit. -/
theorem generated_equation_typed {names : List Lean.Name} {fs : List RecursiveFieldParser.Family}
    {target : RecursiveFieldParser.Family} {motive recursor : Lean.Name → VExpr}
    {type : VExpr} {p : Plan} (hg : generate names fs target motive recursor type = some p)
    {env : VEnv} {U : Nat} {Γ indices : List VExpr} {ctor branch : VExpr}
    (henv : env.Ordered) (hΓ : OnCtx Γ (env.IsType U))
    (hc : env.HasType U Γ ctor type)
    (hindices : Typed env U (context Γ p.domains)
      (DependentTelescope.lift p.domains.length 0 indices) p.resultIndices)
    (hb : env.HasType U Γ branch (p.minorType (motive target.name) ctor))
    (hr : env.HasType U Γ (recursor target.name)
      (recursorType indices target.expr (motive target.name)))
    (hi : ∀ c ∈ p.calls, CallInterface env U (context Γ p.domains) c) :
    (p.equation (motive target.name) ctor branch (recursor target.name)).Typed env U Γ := by
  have htype := (generate_sound hg).1
  have hc' : env.HasType U Γ ctor (p.constructorType target.expr) := htype ▸ hc
  have hw := (foralls_inversion henv (hc'.isType henv hΓ)).1
  exact p.equation_typed henv hw hindices hc' hb hr (generated_calls_typed hg henv hΓ hw hi)

end VibeMath.Research.DependentConstructorPlans
