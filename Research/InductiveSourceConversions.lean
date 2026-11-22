import Research.InductiveTypedSources

/-! Checked changes of the type representation of complete inductive sources.
Names, declaration universes, parameter counts, and all constructor positions are
preserved. Every changed type requires an ordinary typed definitional equality.
This relation is not a native normalization algorithm or an admission rule. -/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceConversions

open InductiveSourceParser

/-- Change only a displayed header type, with a checked conversion in the actual environment. -/
structure Header (env : VEnv) (source target : VConstVal) : Prop where
  /-- The displayed constant remains the same. -/
  name : target.name = source.name
  /-- Its declared universe arguments remain the same. -/
  universes : target.uvars = source.uvars
  /-- The old and new types are definitionally equal at a common sort. -/
  conversion : ∃ u, env.IsDefEq source.uvars [] source.type target.type (.sort u)

/-- Convert a family header and all its constructors in their original order. -/
structure Family (env : VEnv) (source target : VInductiveType) : Prop where
  /-- The same family constant has a converted displayed type. -/
  header : Header env source.toVConstVal target.toVConstVal
  /-- Every original constructor has exactly one converted counterpart. -/
  constructors : List.Forall₂ (Header env) source.ctors target.ctors

/-- A whole source representation with all declaration metadata and positions retained. -/
structure Conversion (env : VEnv) (source target : VInductDecl) : Prop where
  /-- The mutual block keeps its universe count. -/
  universes : target.uvars = source.uvars
  /-- The mutual block keeps its parameter count. -/
  parameters : target.nparams = source.nparams
  /-- Each original family and all its constructors are converted. -/
  families : List.Forall₂ (Family env) source.types target.types

theorem Header.typed {env : VEnv} {source target : VConstVal} (h : Header env source target)
    (ht : HeaderTyped env source) : HeaderTyped env target := by
  obtain ⟨u, he⟩ := h.conversion
  change env.HasType target.uvars [] (.const target.name (VLevel.params target.uvars)) target.type
  rw [h.universes, h.name]
  exact .defeqDF he ht

theorem Header.mono {env env' : VEnv} {source target : VConstVal} (h : Header env source target)
    (he : env ≤ env') : Header env' source target :=
  ⟨h.name, h.universes, h.conversion.imp (fun _ ht => ht.mono he)⟩

theorem Family.mono {env env' : VEnv} {source target : VInductiveType} (h : Family env source target)
    (he : env ≤ env') : Family env' source target :=
  ⟨h.header.mono he, h.constructors.imp (fun _ _ hc => hc.mono he)⟩

theorem Conversion.mono {env env' : VEnv} {source target : VInductDecl} (h : Conversion env source target)
    (he : env ≤ env') : Conversion env' source target :=
  ⟨h.universes, h.parameters, h.families.imp (fun _ _ hf => hf.mono he)⟩

theorem headers_typed {env : VEnv} {source target : List VConstVal}
    (h : List.Forall₂ (Header env) source target) (ht : ∀ src ∈ source, HeaderTyped env src) :
    ∀ dst ∈ target, HeaderTyped env dst := by
  induction h with
  | nil => simp
  | @cons src dst srcs dsts hc _ ih =>
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc.typed (ht src (List.mem_cons_self ..))
    · exact ih (fun c hm => ht c (List.mem_cons_of_mem _ hm)) entry he

theorem families_typed {env : VEnv} {source target : List VInductiveType}
    (h : List.Forall₂ (Family env) source target)
    (ht : ∀ src ∈ source, HeaderTyped env src.toVConstVal ∧ ∀ c ∈ src.ctors, HeaderTyped env c) :
    ∀ dst ∈ target, HeaderTyped env dst.toVConstVal ∧ ∀ c ∈ dst.ctors, HeaderTyped env c := by
  induction h with
  | nil => simp
  | @cons src dst srcs dsts hf _ ih =>
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · have hs := ht src (List.mem_cons_self ..)
      exact ⟨hf.header.typed hs.1, headers_typed hf.constructors hs.2⟩
    · exact ih (fun c hm => ht c (List.mem_cons_of_mem _ hm)) entry he

/-- Generation can use the converted representation in the original environment. -/
theorem Conversion.typed {env : VEnv} {source target : VInductDecl} (h : Conversion env source target)
    (ht : HeadersTyped env source) : HeadersTyped env target := by
  have hall := families_typed h.families (fun src hs => ⟨ht.1 src hs, ht.2 src hs⟩)
  exact ⟨fun dst hd => (hall dst hd).1, fun dst hd => (hall dst hd).2⟩

/-- Literal source lookups followed by checked conversions give the displayed typed interfaces. -/
theorem Conversion.of_present {env : VEnv} {source target : VInductDecl}
    (h : Conversion env source target) (henv : env.Ordered) (ht : HeadersPresent env source) :
    HeadersTyped env target := h.typed (ht.typed henv)

theorem header_names {env : VEnv} {source target : List VConstVal} (h : List.Forall₂ (Header env) source target) :
    target.map VConstVal.name = source.map VConstVal.name := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp only [List.map_cons, hc.name, ih]

theorem family_names {env : VEnv} {source target : List VInductiveType} (h : List.Forall₂ (Family env) source target) :
    target.map (fun src => src.name) = source.map (fun src => src.name) := by
  induction h with
  | nil => rfl
  | cons hf _ ih => simp only [List.map_cons, hf.header.name, ih]

theorem constructor_names {env : VEnv} {source target : List VInductiveType} (h : List.Forall₂ (Family env) source target) :
    target.flatMap (fun src => src.ctors.map VConstVal.name) = source.flatMap (fun src => src.ctors.map VConstVal.name) := by
  induction h with
  | nil => rfl
  | cons hf _ ih => simp only [List.flatMap_cons, header_names hf.constructors, ih]

end VibeMath.Research.InductiveSourceConversions
