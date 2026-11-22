import Research.MutualInterfaceTyping
import Research.MutualMinorPositions
import Research.GeneratedBranchTyping

/-! Derive the exact branch variable used by the complete finite equation frontend. -/

open Lean4Lean

namespace VibeMath.Research.MutualEquations

open MutualHeaders DependentTelescope DependentMinors

theorem constructor_term_add (c : MutualHeaders.Constructor) (f : Indexed) (a b : Nat) :
    (c.term f a).liftN b = c.term f (a + b) := by
  rw [MutualHeaders.Constructor.term_lift c f a, VExpr.liftN_liftN,
    ← MutualHeaders.Constructor.term_lift c f (a + b)]

/-- The frontend's later parse is the exact weakened parse expected by the branch theorem. -/
theorem plan_after_binding {entries : List Entry} {v : VLevel} {types : List VExpr}
    {c : MutualHeaders.Constructor} {f : Indexed} {p : Plan}
    (h : plan entries v types c f = some p) :
    DependentConstructorPlans.generate ((families entries).map Indexed.name)
      (((families entries).map fun g => g.signature (families entries).length).map
        fun g => g.lift types.length 0)
      ((f.signature (families entries).length).lift types.length 0)
      (fun name => (FiniteConstructorPlans.motive (table (families entries)) name).liftN types.length)
      (FiniteConstructorPlans.recursor (interfaces entries v types))
      ((c.type.liftN (families entries).length).liftN types.length) = some p := by
  have hg := (FiniteConstructorPlans.generate_sound h).1
  rw [show FiniteConstructorPlans.motive (interfaces entries v types) =
    (fun name => (FiniteConstructorPlans.motive (table (families entries)) name).liftN types.length)
    from funext (interfaces_motive entries v types)] at hg
  simpa only [List.map_map, Function.comp_def, Indexed.signature_add, VExpr.liftN_liftN] using hg

/-- Constructor order alone selects the correctly typed branch in the generated prefix. -/
theorem branch_typed {env : VEnv} {U : Nat} (Γ : List VExpr)
    {entries : List Entry} {v : VLevel} {types : List VExpr}
    (first rest : List MutualHeaders.Constructor) (c : MutualHeaders.Constructor)
    (ht : minors (families entries) (first ++ c :: rest) = some types)
    {f : Indexed} (hf : (families entries)[c.familyIndex]? = some f) {p : Plan}
    (hp : plan entries v types c f = some p) :
    env.HasType U (context Γ (prefixDomains (families entries) v types)) (.bvar rest.length)
      (p.minorType (FiniteConstructorPlans.motive (interfaces entries v types) f.name)
        (c.term f ((families entries).length + types.length))) := by
  obtain ⟨before, A, after, _, hA, hafter, heq⟩ := minors_split first rest c ht
  obtain ⟨g, p₀, hg, hp₀, hAeq⟩ := minor_source hA
  have hfg : f = g := Option.some.inj (hf.symm.trans hg)
  subst g
  subst A
  subst types
  have hb := DependentConstructorPlans.generated_branch_typed (env := env) (U := U)
    (context Γ (motiveDomains (families entries) v)) before after
    (m := FiniteConstructorPlans.motive (table (families entries)) f.name)
    (ctor := c.term f (families entries).length)
    (FiniteConstructorPlans.generate_sound hp₀).1 (plan_after_binding hp)
  simpa only [prefixDomains, context_append, interfaces_motive, constructor_term_add,
    minors_length hafter] using hb

end VibeMath.Research.MutualEquations
