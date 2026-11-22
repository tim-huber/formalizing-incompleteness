import Research.TelescopeParsing
import Research.MutualHeaderGeneration
import Lean4Lean.Theory.VDecl

/-! Parse actual normalized inductive declarations into generator interfaces.
The parser preserves declaration order, shared parameter binders, every index,
and every constructor. It does not certify positivity, typing, universe bounds,
elimination permission, or admission. Parameter domains here agree syntactically;
conversion and normalization remain separate obligations.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceParser

open DependentTelescope MutualHeaders TelescopeParsing

/-- One source family and exactly its constructors, still grouped in source order. -/
abbrev Group := Indexed × List MutualHeaders.Constructor

/-- Shared parameters and all parsed source families. -/
abbrev Block := List VExpr × List Group

/-- Parse the complete family type, including its actual shared parameter prefix. -/
def family (U : Nat) (parameters : List VExpr) (src : VInductiveType) : Option Indexed := do
  if src.uvars = U then do
    let body ← strip parameters src.type
    let sig ← signature body
    return ⟨src.name, VLevel.params U, freshVariables parameters.length, sig.1, sig.2⟩
  else none

/-- Parse one constructor without discarding or synthesizing any source binders. -/
def constructor (U : Nat) (parameters : List VExpr) (idx : Nat) (src : VConstVal) :
    Option MutualHeaders.Constructor := do
  if src.uvars = U then do
    let body ← strip parameters src.type
    return ⟨idx, src.name, body⟩
  else none

/-- Traverse every constructor in source order, failing on any malformed prefix. -/
def constructors (U : Nat) (parameters : List VExpr) (idx : Nat) :
    List VConstVal → Option (List MutualHeaders.Constructor)
  | [] => some []
  | src :: rest => do
    let c ← constructor U parameters idx src
    let cs ← constructors U parameters idx rest
    return c :: cs

/-- Every family is assigned its actual position in the original mutual block. -/
def groups (U : Nat) (parameters : List VExpr) :
    Nat → List VInductiveType → Option (List Group)
  | _, [] => some []
  | idx, src :: rest => do
    let f ← family U parameters src
    let cs ← constructors U parameters idx src.ctors
    let gs ← groups U parameters (idx + 1) rest
    return (f, cs) :: gs

/-- Derive the shared parameters from the first complete source signature. -/
def parse (d : VInductDecl) : Option Block := do
  let first ← d.types.head?
  let sig ← signature first.type
  if d.nparams ≤ sig.1.length then do
    let parameters := sig.1.take d.nparams
    let gs ← groups d.uvars parameters 0 d.types
    return (parameters, gs)
  else none

/-- Exact reconstruction of a family source, in its original declaration universes. -/
def FamilyMatches (U : Nat) (parameters : List VExpr) (src : VInductiveType) (f : Indexed) : Prop :=
  f.name = src.name ∧ f.levels = VLevel.params U ∧
  f.parameters = freshVariables parameters.length ∧ src.uvars = U ∧
  src.type = foralls parameters (foralls f.indices (.sort f.level))

/-- Exact source reconstruction and actual family position for each constructor. -/
def ConstructorMatches (U : Nat) (parameters : List VExpr) (idx : Nat)
    (src : VConstVal) (c : MutualHeaders.Constructor) : Prop :=
  c.familyIndex = idx ∧ c.name = src.name ∧ src.uvars = U ∧
    src.type = foralls parameters c.type

/-- The correspondence retains every source family and constructor in the same order. -/
def GroupsMatch (U : Nat) (parameters : List VExpr) :
    Nat → List VInductiveType → List Group → Prop
  | _, [], [] => True
  | idx, src :: rest, g :: gs =>
    FamilyMatches U parameters src g.1 ∧
    List.Forall₂ (ConstructorMatches U parameters idx) src.ctors g.2 ∧
    GroupsMatch U parameters (idx + 1) rest gs
  | _, _, _ => False

theorem family_sound {U : Nat} {parameters : List VExpr} {src : VInductiveType} {f : Indexed}
    (h : family U parameters src = some f) : FamilyMatches U parameters src f := by
  unfold family at h
  split_ifs at h with hu
  · have hu : src.uvars = U := by simpa using hu
    obtain ⟨body, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sig, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨rfl, rfl, rfl, hu, ?_⟩
    rw [(strip_iff ..).mp hb, (signature_iff ..).mp hs]

theorem constructor_sound {U idx : Nat} {parameters : List VExpr} {src : VConstVal}
    {c : MutualHeaders.Constructor} (h : constructor U parameters idx src = some c) :
    ConstructorMatches U parameters idx src c := by
  unfold constructor at h
  split_ifs at h with hu
  · have hu : src.uvars = U := by simpa using hu
    obtain ⟨body, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨rfl, rfl, hu, (strip_iff ..).mp hb⟩

theorem constructors_sound {U idx : Nat} {parameters : List VExpr} {srcs : List VConstVal}
    {cs : List MutualHeaders.Constructor} (h : constructors U parameters idx srcs = some cs) :
    List.Forall₂ (ConstructorMatches U parameters idx) srcs cs := by
  induction srcs generalizing cs with
  | nil => cases h; exact .nil
  | cons src rest ih =>
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons (constructor_sound hc) (ih hcs)

theorem groups_sound {U idx : Nat} {parameters : List VExpr} {srcs : List VInductiveType}
    {gs : List Group} (h : groups U parameters idx srcs = some gs) :
    GroupsMatch U parameters idx srcs gs := by
  induction srcs generalizing idx gs with
  | nil => cases h; trivial
  | cons src rest ih =>
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gs, hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨family_sound hf, constructors_sound hc, ih hg⟩

/-- Successful parsing links the entire output to the complete original declaration. -/
theorem parse_sound {d : VInductDecl} {b : Block} (h : parse d = some b) :
    b.1.length = d.nparams ∧ d.types ≠ [] ∧ GroupsMatch d.uvars b.1 0 d.types b.2 := by
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sig, hs, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp at h
  split_ifs at h with hn
  · obtain ⟨gs, hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨by simp [List.length_take, Nat.min_eq_left hn], ?_, groups_sound hg⟩
    intro he
    simp [he] at hf

theorem family_complete {U : Nat} {parameters : List VExpr} {src : VInductiveType} {f : Indexed}
    (h : FamilyMatches U parameters src f) : family U parameters src = some f := by
  obtain ⟨hn, hl, hp, hu, ht⟩ := h
  have hs := (strip_iff parameters src.type (foralls f.indices (.sort f.level))).mpr ht
  have hi := (signature_iff (foralls f.indices (.sort f.level)) f.indices f.level).mpr rfl
  simp only [family, hu, ↓reduceIte, hs, Option.bind_eq_bind,
    Option.bind_some, hi, Option.pure_def]
  congr 1
  cases f
  simp_all

theorem constructor_complete {U idx : Nat} {parameters : List VExpr} {src : VConstVal}
    {c : MutualHeaders.Constructor} (h : ConstructorMatches U parameters idx src c) :
    constructor U parameters idx src = some c := by
  obtain ⟨hi, hn, hu, ht⟩ := h
  have hs := (strip_iff parameters src.type c.type).mpr ht
  simp only [constructor, hu, ↓reduceIte, hs, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  congr 1
  cases c
  simp_all

theorem constructors_complete {U idx : Nat} {parameters : List VExpr} {srcs : List VConstVal}
    {cs : List MutualHeaders.Constructor}
    (h : List.Forall₂ (ConstructorMatches U parameters idx) srcs cs) :
    constructors U parameters idx srcs = some cs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [constructors, constructor_complete h, ih]

theorem groups_complete {U idx : Nat} {parameters : List VExpr} {srcs : List VInductiveType}
    {gs : List Group} (h : GroupsMatch U parameters idx srcs gs) :
    groups U parameters idx srcs = some gs := by
  induction srcs generalizing idx gs with
  | nil => cases gs <;> first | rfl | contradiction
  | cons src rest ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨hf, hc, hg⟩ := h
      rcases g with ⟨f, cs⟩
      simp [groups, family_complete hf, constructors_complete hc, ih hg]

/-- Every nonempty normalized declaration with literal shared parameters is parsed.
This is coverage of source extraction, not coverage of native inductive admission. -/
theorem parse_complete {d : VInductDecl} {b : Block}
    (hp : b.1.length = d.nparams) (hne : d.types ≠ [])
    (h : GroupsMatch d.uvars b.1 0 d.types b.2) : parse d = some b := by
  cases ht : d.types with
  | nil => exact False.elim (hne ht)
  | cons src rest =>
    cases hg : b.2 with
    | nil => simp [ht, hg, GroupsMatch] at h
    | cons g gs =>
      have hh := h
      rw [ht, hg] at hh
      have hs : signature src.type = some (b.1 ++ g.1.indices, g.1.level) :=
        (signature_iff ..).mpr (hh.1.2.2.2.2.trans (foralls_append ..).symm)
      have hgroups := groups_complete h
      unfold parse
      simp only [ht, List.head?_cons, Option.bind_eq_bind, Option.bind_some, hs, ← hp, List.length_append,
        Nat.le_add_right, ↓reduceIte, List.take_left]
      rw [← ht, hgroups]
      rfl

end VibeMath.Research.InductiveSourceParser
