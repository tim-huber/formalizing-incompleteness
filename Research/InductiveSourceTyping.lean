import Research.InductiveSourceParser

/-! Ordinary source typing for the parsed family and constructor interfaces.
Exact installed source headers suffice. Universe substitution changes only the
uses of those headers; it does not insert an elimination universe into the
original declarations themselves.
-/

open Lean4Lean

namespace VibeMath.Research

open DependentTelescope DependentArguments MutualHeaders

theorem DependentTelescope.context_levels (Γ ds : List VExpr) (us : List VLevel) :
    (context Γ ds).map (VExpr.instL us) =
      context (Γ.map (VExpr.instL us)) (ds.map (VExpr.instL us)) := by
  induction ds generalizing Γ <;> simp [context, *]

theorem DependentArguments.apply_levels (f : VExpr) (args : List VExpr) (us : List VLevel) :
    (apply f args).instL us = apply (f.instL us) (args.map (VExpr.instL us)) := by
  induction args generalizing f <;> simp [apply, VExpr.instL, *]

/-- Instantiate every universe occurrence in an indexed source interface. -/
def MutualHeaders.Indexed.instL (f : Indexed) (us : List VLevel) : Indexed :=
  ⟨f.name, f.levels.map (VLevel.inst us), f.parameters.map (VExpr.instL us),
    f.indices.map (VExpr.instL us), f.level.inst us⟩

/-- Instantiate the source constructor type, preserving its name and family position. -/
def MutualHeaders.Constructor.instL (c : MutualHeaders.Constructor) (us : List VLevel) :
    MutualHeaders.Constructor := ⟨c.familyIndex, c.name, c.type.instL us⟩

theorem MutualHeaders.Indexed.family_instL (f : Indexed) (us : List VLevel) :
    (f.instL us).family.expr = f.family.expr.instL us := by
  simp [Indexed.instL, Indexed.family, apply_levels, VExpr.instL]

theorem MutualHeaders.Indexed.typed_instL {env : VEnv} {U U' : Nat} {Γ : List VExpr}
    {f : Indexed} {us : List VLevel} (hu : ∀ u ∈ us, u.WF U')
    (h : f.family.Typed env U Γ) :
    (f.instL us).family.Typed env U' (Γ.map (VExpr.instL us)) := by
  have hs := h.instL hu
  simpa only [MutualRecursors.Family.Typed, Indexed.family, Indexed.instL,
    apply_levels, VExpr.instL, foralls_levels] using hs

namespace InductiveSourceParser

/-- The parsed interface's family typing is derived from the original installed header. -/
theorem FamilyMatches.typed {env : VEnv} {U : Nat} {parameters : List VExpr}
    {src : VInductiveType} {f : Indexed} (h : FamilyMatches U parameters src f)
    (henv : env.Ordered) (hl : env.constants src.name = some src.toVConstant) :
    f.family.Typed env U (context [] parameters) := by
  obtain ⟨hn, hus, hp, hu, ht⟩ := h
  have hc := VEnv.HasType.const0 hl (henv.constWF hl)
  change env.HasType src.uvars [] (.const src.name (VLevel.params src.uvars)) src.type at hc
  rw [hu, ht] at hc
  have ha := applyFresh_typed henv hc
  simpa only [MutualRecursors.Family.Typed, Indexed.family, hn, hus, hp,
    applyFresh_eq, VExpr.liftN] using ha

/-- Shared parameter well-formedness follows from the source family header itself. -/
theorem FamilyMatches.parameters_wf {env : VEnv} {U : Nat} {parameters : List VExpr}
    {src : VInductiveType} {f : Indexed} (h : FamilyMatches U parameters src f)
    (henv : env.Ordered) (hl : env.constants src.name = some src.toVConstant) :
    WellFormed env U [] parameters := by
  have hw := henv.constWF hl
  change env.IsType src.uvars [] src.type at hw
  rw [h.2.2.2.1, h.2.2.2.2] at hw
  exact (foralls_inversion henv hw).1

/-- Applying the exact source constructor to its shared variables gives the parsed body type. -/
theorem ConstructorMatches.typed {env : VEnv} {U idx : Nat} {parameters : List VExpr}
    {src : VConstVal} {c : MutualHeaders.Constructor} {f : Indexed}
    (h : ConstructorMatches U parameters idx src c)
    (henv : env.Ordered) (hl : env.constants src.name = some src.toVConstant)
    (hu : f.levels = VLevel.params U) (hp : f.parameters = freshVariables parameters.length) :
    env.HasType U (context [] parameters) (c.term f 0) c.type := by
  obtain ⟨_, hn, hus, ht⟩ := h
  have hc := VEnv.HasType.const0 hl (henv.constWF hl)
  change env.HasType src.uvars [] (.const src.name (VLevel.params src.uvars)) src.type at hc
  rw [hus, ht] at hc
  have ha := applyFresh_typed henv hc
  simpa [Constructor.term, hn, hu, hp, applyFresh_eq, VExpr.liftN] using ha

end InductiveSourceParser

end VibeMath.Research
