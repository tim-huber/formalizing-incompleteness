import Research.InductiveSourceFacts
import Research.MutualRecursorHeaders

/-! Derive recursor inputs from a complete parsed source block.
Large elimination introduces a fresh universe only for recursors and shifts all
uses of original universes accordingly. Source declarations retain their original
universe counts. Permission for the supplied elimination flag is checked separately.
-/

open Lean4Lean

namespace VibeMath.Research

open DependentTelescope DependentArguments MutualHeaders InductiveSourceParser

theorem DependentTelescope.freshVariables_levels (n : Nat) (us : List VLevel) :
    (freshVariables n).map (VExpr.instL us) = freshVariables n := by
  induction n <;> simp [freshVariables, VExpr.instL, *]

theorem DependentTelescope.WellFormed.instL {env : VEnv} {U U' : Nat} {Γ ds : List VExpr}
    {us : List VLevel} (h : WellFormed env U Γ ds) (hu : ∀ u ∈ us, u.WF U') :
    WellFormed env U' (Γ.map (VExpr.instL us)) (ds.map (VExpr.instL us)) := by
  induction ds generalizing Γ with
  | nil => trivial
  | cons A ds ih => exact ⟨h.1.instL hu, ih h.2⟩

theorem MutualHeaders.Constructor.term0_instL (c : MutualHeaders.Constructor)
    (f : Indexed) (us : List VLevel) :
    (c.instL us).term (f.instL us) 0 = (c.term f 0).instL us := by
  simp [Constructor.instL, Constructor.term, Indexed.instL, apply_levels, VExpr.instL, Function.comp_def]

namespace InductiveRecursorInputs

/-- Number of universes for the recursors; source headers still use `U`. -/
def universes (U : Nat) (large : Bool) : Nat := U + if large then 1 else 0

/-- Instantiate original declaration universes, reserving index zero for large elimination. -/
def levels (U : Nat) (large : Bool) : List VLevel :=
  (List.range U).map fun i => .param (i + if large then 1 else 0)

/-- Recursors eliminate into a fresh arbitrary sort precisely when the flag permits it. -/
def elimination (large : Bool) : VLevel := if large then .param 0 else .zero

/-- Shared source parameters, instantiated into the recursors' universe context. -/
def parameters (U : Nat) (large : Bool) (b : Block) : List VExpr :=
  b.1.map (VExpr.instL (levels U large))

/-- The recursor names and all application arguments are derived, not caller supplied. -/
def entries (U : Nat) (large : Bool) (b : Block) : List MutualEquations.Entry :=
  b.2.map fun g => (g.1.instL (levels U large), .str g.1.name "rec", VLevel.params (universes U large))

/-- Flatten the complete source constructors and instantiate their universe uses. -/
def constructors (U : Nat) (large : Bool) (b : Block) : List MutualHeaders.Constructor :=
  (b.2.flatMap Prod.snd).map fun c => c.instL (levels U large)

theorem levels_length (U : Nat) (large : Bool) : (levels U large).length = U := by
  simp [levels]

theorem levels_wf (U : Nat) (large : Bool) : ∀ u ∈ levels U large, u.WF (universes U large) := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  have hi := List.mem_range.mp hi
  change i + (if large then 1 else 0) < U + (if large then 1 else 0)
  omega

theorem elimination_wf (U : Nat) (large : Bool) : (elimination large).WF (universes U large) := by
  cases large <;> simp [elimination, universes, VLevel.WF]

/-- Parser success automatically discharges the canonical recursor-application premise. -/
theorem canonical {d : VInductDecl} {b : Block} (h : parse d = some b) (large : Bool) :
    MutualEquations.CanonicalArguments (entries d.uvars large b) (parameters d.uvars large b)
      (universes d.uvars large) := by
  intro entry he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, hp⟩ := parse_canonical h g hg
  refine ⟨?_, rfl⟩
  simp only [Indexed.instL, hp, freshVariables_levels, parameters, List.length_map]

theorem names {d : VInductDecl} {b : Block} (h : parse d = some b) (large : Bool) :
    ((MutualEquations.families (entries d.uvars large b)).map Indexed.name) =
      d.types.map (fun src => src.name) := by
  simpa only [MutualEquations.families, entries, List.map_map, Function.comp_def, Indexed.instL]
    using (parse_sound h).2.2.names

/-- Instantiated shared parameters are typed from the original installed declarations. -/
theorem parameters_wf {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersPresent env d) (large : Bool) :
    WellFormed env (universes d.uvars large) [] (parameters d.uvars large b) :=
  (parse_parameters_wf henv h hh).instL (levels_wf d.uvars large)

/-- Every generated family interface has its type in the actual recursor universe context. -/
theorem families_typed {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersPresent env d) (large : Bool) :
    ∀ f ∈ MutualEquations.families (entries d.uvars large b),
      f.family.Typed env (universes d.uvars large) (context [] (parameters d.uvars large b)) := by
  intro f hf
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  simpa only [parameters, context_levels, List.map_nil] using
    Indexed.typed_instL (levels_wf d.uvars large) (parse_families_typed henv h hh g hg)

/-- Every source constructor is typed after the same universe substitution and parameter binding. -/
theorem constructors_typed {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersPresent env d) (large : Bool) :
    ∀ c ∈ constructors d.uvars large b,
      ∀ f ∈ MutualEquations.families (entries d.uvars large b),
        env.HasType (universes d.uvars large) (context [] (parameters d.uvars large b))
          (c.term f 0) c.type := by
  intro c hc f hf
  obtain ⟨src, hs, rfl⟩ := List.mem_map.mp hc
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  have ht := (parse_constructors_typed henv h hh src hs g hg).instL (levels_wf d.uvars large)
  simpa only [parameters, context_levels, List.map_nil, ← Constructor.term0_instL, Constructor.instL] using ht

end InductiveRecursorInputs

end VibeMath.Research
