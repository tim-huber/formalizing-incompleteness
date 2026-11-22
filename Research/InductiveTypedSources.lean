import Research.InductiveSourceFacts

/-! Parsed inductive interfaces need the original constants to have the displayed
types, not literal equality of their stored headers. This separates generation
from the syntactic normalization boundary while retaining ordinary core typing. -/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceParser

open DependentTelescope MutualHeaders

/-- A source constant has its displayed type at its own declaration universes. -/
def HeaderTyped (env : VEnv) (src : VConstVal) : Prop :=
  env.HasType src.uvars [] (.const src.name (VLevel.params src.uvars)) src.type

/-- Every family and constructor constant has the displayed source type. -/
def HeadersTyped (env : VEnv) (d : VInductDecl) : Prop :=
  (∀ src ∈ d.types, HeaderTyped env src.toVConstVal) ∧
    ∀ src ∈ d.types, ∀ ctor ∈ src.ctors, HeaderTyped env ctor

theorem HeaderTyped.of_lookup {env : VEnv} {src : VConstVal} (henv : env.Ordered)
    (h : env.constants src.name = some src.toVConstant) : HeaderTyped env src :=
  VEnv.HasType.const0 h (henv.constWF h)

theorem HeaderTyped.mono {env env' : VEnv} {src : VConstVal} (h : HeaderTyped env src) (he : env ≤ env') :
    HeaderTyped env' src := VEnv.HasType.mono he h

/-- Checked definitional conversion can change the displayed type without changing the declaration. -/
theorem HeaderTyped.convert {env : VEnv} {src : VConstVal} {B : VExpr} {u : VLevel}
    (h : HeaderTyped env src) (he : env.IsDefEq src.uvars [] src.type B (.sort u)) :
    HeaderTyped env {src with type := B} := .defeqDF he h

theorem HeadersPresent.typed {env : VEnv} {d : VInductDecl} (h : HeadersPresent env d)
    (henv : env.Ordered) : HeadersTyped env d :=
  ⟨fun _ hs => HeaderTyped.of_lookup henv (h.1 _ hs),
    fun _ hs _ hc => HeaderTyped.of_lookup henv (h.2 _ hs _ hc)⟩

theorem HeadersTyped.mono {env env' : VEnv} {d : VInductDecl} (h : HeadersTyped env d) (he : env ≤ env') :
    HeadersTyped env' d := ⟨fun _ hs => (h.1 _ hs).mono he, fun _ hs _ hc => (h.2 _ hs _ hc).mono he⟩

theorem FamilyMatches.typed_interface {env : VEnv} {U : Nat} {parameters : List VExpr}
    {src : VInductiveType} {f : Indexed} (h : FamilyMatches U parameters src f)
    (henv : env.Ordered) (hc : HeaderTyped env src.toVConstVal) :
    f.family.Typed env U (context [] parameters) := by
  obtain ⟨hn, hus, hp, hu, ht⟩ := h
  change env.HasType src.uvars [] (.const src.name (VLevel.params src.uvars)) src.type at hc
  rw [hu, ht] at hc
  have ha := applyFresh_typed henv hc
  simpa only [MutualRecursors.Family.Typed, Indexed.family, hn, hus, hp, applyFresh_eq, VExpr.liftN] using ha

theorem FamilyMatches.parameters_interface {env : VEnv} {U : Nat} {parameters : List VExpr}
    {src : VInductiveType} {f : Indexed} (h : FamilyMatches U parameters src f)
    (henv : env.Ordered) (hc : HeaderTyped env src.toVConstVal) : WellFormed env U [] parameters := by
  change env.HasType src.uvars [] (.const src.name (VLevel.params src.uvars)) src.type at hc
  have hw : env.IsType src.uvars [] src.type := hc.isType henv trivial
  rw [h.2.2.2.1, h.2.2.2.2] at hw
  exact (foralls_inversion henv hw).1

theorem ConstructorMatches.typed_interface {env : VEnv} {U idx : Nat} {parameters : List VExpr}
    {src : VConstVal} {c : MutualHeaders.Constructor} {f : Indexed}
    (h : ConstructorMatches U parameters idx src c) (henv : env.Ordered) (hc : HeaderTyped env src)
    (hu : f.levels = VLevel.params U) (hp : f.parameters = freshVariables parameters.length) :
    env.HasType U (context [] parameters) (c.term f 0) c.type := by
  obtain ⟨_, hn, hus, ht⟩ := h
  change env.HasType src.uvars [] (.const src.name (VLevel.params src.uvars)) src.type at hc
  rw [hus, ht] at hc
  have ha := applyFresh_typed henv hc
  simpa [Constructor.term, hn, hu, hp, applyFresh_eq, VExpr.liftN] using ha

theorem parse_families_interfaces {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersTyped env d) :
    ∀ g ∈ b.2, g.1.family.Typed env d.uvars (context [] b.1) := by
  intro g hg
  obtain ⟨src, hs, hm⟩ := (parse_sound h).2.2.family hg
  exact hm.typed_interface henv (hh.1 src hs)

theorem parse_constructors_interfaces {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersTyped env d) :
    ∀ c ∈ b.2.flatMap Prod.snd, ∀ g ∈ b.2,
      env.HasType d.uvars (context [] b.1) (c.term g.1 0) c.type := by
  intro c hc g hg
  obtain ⟨src, hs, ctor, hctor, hm⟩ := (parse_sound h).2.2.constructor hc
  obtain ⟨hu, hp⟩ := parse_canonical h g hg
  exact hm.typed_interface henv (hh.2 src hs ctor hctor) hu hp

theorem parse_parameters_interfaces {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersTyped env d) : WellFormed env d.uvars [] b.1 := by
  obtain ⟨_, hne, hm⟩ := parse_sound h
  cases hs : d.types with
  | nil => exact False.elim (hne hs)
  | cons src rest =>
    rw [hs] at hm
    cases gs : b.2 with
    | nil => simp [gs, GroupsMatch] at hm
    | cons g gs =>
      rw [gs] at hm
      exact hm.1.parameters_interface henv (hh.1 src (by simp [hs]))

end VibeMath.Research.InductiveSourceParser
