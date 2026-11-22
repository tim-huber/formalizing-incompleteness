import Research.MutualHeaderGeneration

/-! Type the complete generated indexed mutual recursor headers.
Every minor type is derived from its source constructor and ordinary index/motive
typing obligations. Recursor headers, recursive-call typing, and generated minor
typing are not assumed. Shared parameters can then close the result uniformly.
-/

open Lean4Lean

namespace VibeMath.Research.MutualHeaders

open DependentTelescope DependentArguments DependentMinors

theorem motiveDomains_wellFormed {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) (hΓ : OnCtx Γ (env.IsType U)) (fs : List Indexed) (v : VLevel)
    (hv : v.WF U) (hf : ∀ f ∈ fs, f.family.Typed env U Γ) :
    WellFormed env U Γ (motiveDomains fs v) := by
  apply MutualRecursors.motives_wellFormed henv hΓ v hv
  intro f hmem
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
  exact hf g hg

/-- Select the actual bound motive for a known family, with its exact indexed type. -/
theorem motive_typed {env : VEnv} {U : Nat} (Γ : List VExpr) (fs : List Indexed) (v : VLevel)
    (hn : (fs.map Indexed.name).Nodup) {f : Indexed} (hf : f ∈ fs) :
    env.HasType U (context Γ (motiveDomains fs v)) (FiniteConstructorPlans.motive (table fs) f.name)
      (motiveType (DependentTelescope.lift fs.length 0 f.indices) (f.signature fs.length).expr v) := by
  have hn' : ((fs.map Indexed.family).map MutualRecursors.Family.name).Nodup := by
    simpa only [List.map_map, Function.comp_def, Indexed.family] using hn
  have h := MutualRecursors.motiveTable_typed (env := env) (U := U) Γ v (fs.map Indexed.family) hn'
    (List.mem_map.mpr ⟨f, hf, rfl⟩)
  simpa only [motiveDomains, table, MutualRecursors.Family.motive, List.length_map,
    Indexed.signature_expr, Indexed.family] using h

/-- Ordinary constructor and index typing obligations after the generated motives.
The computed plan fixes all field positions and generated expressions. No judgment
about the generated minor or recursor header is included among these premises. -/
def Constructor.Obligations (env : VEnv) (U : Nat) (Γ : List VExpr)
    (fs : List Indexed) (v : VLevel) (c : Constructor) : Prop :=
  ∀ f p, fs[c.familyIndex]? = some f → planFor fs c f = some p →
    env.HasType U Γ (c.term f 0) c.type ∧
    Typed env U (context (context Γ (motiveDomains fs v)) p.domains)
      (DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift fs.length 0 f.indices))
      p.resultIndices ∧
    ∀ call ∈ p.calls,
      DependentConstructorPlans.MotiveInterface env U
        (context (context Γ (motiveDomains fs v)) p.domains) call

/-- Each successful minor generation yields a type from source and index typing only. -/
theorem minor_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (fs : List Indexed) (v : VLevel) (hv : v.WF U)
    (hn : (fs.map Indexed.name).Nodup) (hf : ∀ f ∈ fs, f.family.Typed env U Γ)
    {c : Constructor} {A : VExpr} (hc : c.Obligations env U Γ fs v) (h : minor fs c = some A) :
    env.IsType U (context Γ (motiveDomains fs v)) A := by
  obtain ⟨f, hget, hbody⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, heq⟩ := Option.bind_eq_some_iff.mp hbody
  cases heq
  obtain ⟨hctor, hindices, hcalls⟩ := hc f p hget hp
  have hΓM := (motiveDomains_wellFormed henv hΓ fs v hv hf).onCtx hΓ
  have hctor' : env.HasType U (context Γ (motiveDomains fs v)) (c.term f fs.length)
      (c.type.liftN fs.length) := by
    simpa only [motiveDomains_length, ← Constructor.term_lift] using weaken henv hctor (motiveDomains fs v)
  exact DependentConstructorPlans.generated_minor_typed
    (FiniteConstructorPlans.generate_sound hp).1 henv hΓM hctor' hindices
    (motive_typed Γ fs v hn (List.mem_of_getElem? hget)) hcalls

/-- The complete minor list is typed without assuming any recursor is already installed. -/
theorem minors_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (fs : List Indexed) (v : VLevel) (hv : v.WF U)
    (hn : (fs.map Indexed.name).Nodup) (hf : ∀ f ∈ fs, f.family.Typed env U Γ)
    {cs : List Constructor} {types : List VExpr}
    (hc : ∀ c ∈ cs, c.Obligations env U Γ fs v) (h : minors fs cs = some types) :
    ∀ A ∈ types, env.IsType U (context Γ (motiveDomains fs v)) A := by
  induction cs generalizing types with
  | nil => cases h; simp
  | cons c cs ih =>
    obtain ⟨A, hA, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, heq⟩ := Option.bind_eq_some_iff.mp htail
    cases heq
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact minor_typed henv hΓ fs v hv hn hf (hc c (List.mem_cons_self ..)) hA
    · exact ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hrest B hB

/-- Complete recursor headers for arbitrary indexed mutual blocks are well-formed.
The source and index obligations remain explicit, as does permission for the chosen
elimination universe at the later declaration-admission boundary. -/
theorem generate_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (fs : List Indexed) (v : VLevel) (hv : v.WF U)
    (hn : (fs.map Indexed.name).Nodup) (hf : ∀ f ∈ fs, f.family.Typed env U Γ)
    {cs : List Constructor} {targetIndex : Nat} {type : VExpr}
    (hc : ∀ c ∈ cs, c.Obligations env U Γ fs v)
    (h : generate fs v cs targetIndex = some type) : env.IsType U Γ type := by
  obtain ⟨f, hget, hbody⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨types, htypes, heq⟩ := Option.bind_eq_some_iff.mp hbody
  cases heq
  have hw := motiveDomains_wellFormed henv hΓ fs v hv hf
  apply foralls_typed hw
  apply hypotheses_typed henv types (minors_typed henv hΓ fs v hv hn hf hc htypes)
  exact MutualRecursors.recursorType_typed henv (hw.onCtx hΓ)
    (motive_typed Γ fs v hn (List.mem_of_getElem? hget))

/-- Shared parameters close the generated recursor header using the same dependent binder rules. -/
theorem close_parameters {env : VEnv} {U : Nat} {parameters : List VExpr} {type : VExpr}
    (hw : WellFormed env U [] parameters) (ht : env.IsType U (context [] parameters) type) :
    env.IsType U [] (foralls parameters type) := foralls_typed hw ht

end VibeMath.Research.MutualHeaders
