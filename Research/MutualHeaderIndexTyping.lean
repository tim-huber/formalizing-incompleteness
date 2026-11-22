import Research.MutualHeaderTyping
import Research.RecursiveCallOrigins

/-! Generate headers from source constructors and index typing alone.
Every recursive hypothesis receives its motive from the actual generated binders.
-/

open Lean4Lean

namespace VibeMath.Research.MutualHeaders

open DependentTelescope DependentArguments DependentMinors

/-- Recursive-field index typing in the common motive context, before minor binding. -/
def CallIndices (env : VEnv) (U : Nat) (Γ : List VExpr) (fs : List Indexed) (v : VLevel) (p : Plan) : Prop :=
  ∀ call ∈ p.calls, ∀ f ∈ fs,
    call.family = (f.signature fs.length).expr.liftN p.domains.length →
    Typed env U (context (context (context Γ (motiveDomains fs v)) p.domains) call.argument.domains)
      (DependentTelescope.lift call.argument.domains.length 0
        (DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift fs.length 0 f.indices)))
      call.argument.indices

theorem call_motives {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (fs : List Indexed) (v : VLevel) (hn : (fs.map Indexed.name).Nodup)
    {c : Constructor} {target : Indexed} {p : Plan} (hp : planFor fs c target = some p)
    (hi : CallIndices env U Γ fs v p) :
    ∀ call ∈ p.calls, DependentConstructorPlans.MotiveInterface env U
      (context (context Γ (motiveDomains fs v)) p.domains) call := by
  intro call hcall
  obtain ⟨g, hg, hfamily, hmotive, _⟩ :=
    DependentConstructorPlans.generated_calls_origin (FiniteConstructorPlans.generate_sound hp).1 hcall
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  refine ⟨DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift fs.length 0 f.indices),
    v, hi call hcall f hf hfamily, ?_⟩
  rw [hmotive, hfamily]
  exact weaken_motive henv (motive_typed Γ fs v hn hf) p.domains

/-- Source constructor and result/recursive index typing suffice to form its minor. -/
def Constructor.IndexInputs (env : VEnv) (U : Nat) (Γ : List VExpr)
    (fs : List Indexed) (v : VLevel) (c : Constructor) : Prop :=
  ∀ f p, fs[c.familyIndex]? = some f → planFor fs c f = some p →
    env.HasType U Γ (c.term f 0) c.type ∧
    Typed env U (context (context Γ (motiveDomains fs v)) p.domains)
      (DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift fs.length 0 f.indices))
      p.resultIndices ∧ CallIndices env U Γ fs v p

theorem Constructor.IndexInputs.obligations {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) {fs : List Indexed} {v : VLevel} (hn : (fs.map Indexed.name).Nodup)
    {c : Constructor} (h : c.IndexInputs env U Γ fs v) : c.Obligations env U Γ fs v := by
  intro f p hf hp
  obtain ⟨hctor, hindices, hcall⟩ := h f p hf hp
  exact ⟨hctor, hindices, call_motives henv fs v hn hp hcall⟩

/-- Header typing has no separately supplied generated motive-interface judgments. -/
theorem generate_typed_from_indices {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (fs : List Indexed) (v : VLevel) (hv : v.WF U)
    (hn : (fs.map Indexed.name).Nodup) (hf : ∀ f ∈ fs, f.family.Typed env U Γ)
    {cs : List Constructor} {targetIndex : Nat} {type : VExpr}
    (hc : ∀ c ∈ cs, c.IndexInputs env U Γ fs v)
    (h : generate fs v cs targetIndex = some type) : env.IsType U Γ type :=
  generate_typed henv hΓ fs v hv hn hf (fun c hmem => (hc c hmem).obligations henv hn) h

end VibeMath.Research.MutualHeaders
