import Research.InductiveSourceTyping

/-! Recover complete source evidence for every parsed family and constructor.
These lemmas make the parser's exact correspondence usable after flattening the
mutual block for header and equation generation.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceParser

open DependentTelescope MutualHeaders

theorem GroupsMatch.family {U idx : Nat} {parameters : List VExpr}
    {srcs : List VInductiveType} {gs : List Group}
    (h : GroupsMatch U parameters idx srcs gs) {g : Group} (hg : g ∈ gs) :
    ∃ src ∈ srcs, FamilyMatches U parameters src g.1 := by
  induction srcs generalizing idx gs with
  | nil => cases gs <;> simp_all [GroupsMatch]
  | cons src rest ih =>
    cases gs with
    | nil => contradiction
    | cons first gs =>
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨src, List.mem_cons_self .., h.1⟩
      · obtain ⟨t, ht, hm⟩ := ih h.2.2 hg
        exact ⟨t, List.mem_cons_of_mem _ ht, hm⟩

theorem constructor_source {U idx : Nat} {parameters : List VExpr}
    {srcs : List VConstVal} {cs : List MutualHeaders.Constructor}
    (h : List.Forall₂ (ConstructorMatches U parameters idx) srcs cs)
    {c : MutualHeaders.Constructor} (hc : c ∈ cs) :
    ∃ src ∈ srcs, ConstructorMatches U parameters c.familyIndex src c := by
  induction h with
  | nil => cases hc
  | @cons src first srcs cs hm _ ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨src, List.mem_cons_self .., hm.1 ▸ hm⟩
    · obtain ⟨t, ht, hm⟩ := ih hc
      exact ⟨t, List.mem_cons_of_mem _ ht, hm⟩

theorem GroupsMatch.constructor {U idx : Nat} {parameters : List VExpr}
    {srcs : List VInductiveType} {gs : List Group}
    (h : GroupsMatch U parameters idx srcs gs)
    {c : MutualHeaders.Constructor} (hc : c ∈ gs.flatMap Prod.snd) :
    ∃ src ∈ srcs, ∃ ctor ∈ src.ctors, ConstructorMatches U parameters c.familyIndex ctor c := by
  induction srcs generalizing idx gs with
  | nil => cases gs <;> simp_all [GroupsMatch]
  | cons src rest ih =>
    cases gs with
    | nil => contradiction
    | cons first gs =>
      change c ∈ first.2 ++ gs.flatMap Prod.snd at hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨ctor, hctor, hm⟩ := constructor_source h.2.1 hc
        exact ⟨src, List.mem_cons_self .., ctor, hctor, hm⟩
      · obtain ⟨src, hs, ctor, hc, hm⟩ := ih h.2.2 hc
        exact ⟨src, List.mem_cons_of_mem _ hs, ctor, hc, hm⟩

theorem GroupsMatch.names {U idx : Nat} {parameters : List VExpr}
    {srcs : List VInductiveType} {gs : List Group}
    (h : GroupsMatch U parameters idx srcs gs) :
    gs.map (fun g => g.1.name) = srcs.map (fun src => src.name) := by
  induction srcs generalizing idx gs with
  | nil => cases gs <;> first | rfl | contradiction
  | cons src rest ih =>
    cases gs with
    | nil => contradiction
    | cons g gs => simp only [List.map_cons, h.1.1, ih h.2.2]

/-- Every parsed family has the actual common parameter variables and original universes. -/
theorem parse_canonical {d : VInductDecl} {b : Block} (h : parse d = some b) :
    ∀ g ∈ b.2, g.1.levels = VLevel.params d.uvars ∧
      g.1.parameters = freshVariables b.1.length := by
  intro g hg
  obtain ⟨_, _, hm⟩ := (parse_sound h).2.2.family hg
  exact ⟨hm.2.1, hm.2.2.1⟩

/-- Installed original source declarations, with no generated recursor headers required. -/
def HeadersPresent (env : VEnv) (d : VInductDecl) : Prop :=
  (∀ src ∈ d.types, env.constants src.name = some src.toVConstant) ∧
  ∀ src ∈ d.types, ∀ ctor ∈ src.ctors, env.constants ctor.name = some ctor.toVConstant

theorem parse_families_typed {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersPresent env d) :
    ∀ g ∈ b.2, g.1.family.Typed env d.uvars (context [] b.1) := by
  intro g hg
  obtain ⟨src, hs, hm⟩ := (parse_sound h).2.2.family hg
  exact hm.typed henv (hh.1 src hs)

theorem parse_constructors_typed {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersPresent env d) :
    ∀ c ∈ b.2.flatMap Prod.snd, ∀ g ∈ b.2,
      env.HasType d.uvars (context [] b.1) (c.term g.1 0) c.type := by
  intro c hc g hg
  obtain ⟨src, hs, ctor, hc, hm⟩ := (parse_sound h).2.2.constructor hc
  obtain ⟨hu, hp⟩ := parse_canonical h g hg
  exact hm.typed henv (hh.2 src hs ctor hc) hu hp

theorem parse_parameters_wf {env : VEnv} {d : VInductDecl} {b : Block}
    (henv : env.Ordered) (h : parse d = some b) (hh : HeadersPresent env d) :
    WellFormed env d.uvars [] b.1 := by
  obtain ⟨_, hne, hm⟩ := parse_sound h
  cases hs : d.types with
  | nil => exact False.elim (hne hs)
  | cons src rest =>
    rw [hs] at hm
    cases gs : b.2 with
    | nil => simp [gs, GroupsMatch] at hm
    | cons g gs =>
      rw [gs] at hm
      exact hm.1.parameters_wf henv (hh.1 src (by simp [hs]))

end VibeMath.Research.InductiveSourceParser
