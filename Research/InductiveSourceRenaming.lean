import Research.DeclarationRenaming
import Research.DependentRenaming
import Research.InductiveSourceParser
import Research.InductiveSourceHeaders

/-! Renaming complete normalized sources preserves their exact parsed interfaces.
The proof uses source reconstruction and parser coverage, so successful parsing
does not depend on an unproved traversal equivalence.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveRenaming

open ConstantRenaming InductiveSourceParser MutualHeaders

/-- Rename family names and all parameter/index expressions, preserving universes. -/
def indexed (ρ : Lean.Name → Lean.Name) (f : Indexed) : Indexed :=
  ⟨ρ f.name, f.levels, f.parameters.map (expr ρ), f.indices.map (expr ρ), f.level⟩

/-- Rename a constructor name and body, retaining its position in the mutual block. -/
def constructor (ρ : Lean.Name → Lean.Name) (c : MutualHeaders.Constructor) : MutualHeaders.Constructor :=
  ⟨c.familyIndex, ρ c.name, expr ρ c.type⟩

/-- Rename a source group without changing constructor order. -/
def group (ρ : Lean.Name → Lean.Name) (g : Group) : Group :=
  (indexed ρ g.1, g.2.map (constructor ρ))

/-- Rename shared domains and all grouped source interfaces. -/
def block (ρ : Lean.Name → Lean.Name) (b : Block) : Block :=
  (b.1.map (expr ρ), b.2.map (group ρ))

variable (ρ : Equiv.Perm Lean.Name)

theorem family_matches {U : Nat} {ps : List VExpr} {src : VInductiveType} {f : Indexed}
    (h : FamilyMatches U ps src f) :
    FamilyMatches U (ps.map (expr ρ)) (AdmissionRenaming.inductiveType ρ src) (indexed ρ f) := by
  obtain ⟨hn, hl, hps, hu, ht⟩ := h
  refine ⟨congrArg ρ hn, hl, ?_, hu, ?_⟩
  · simp only [indexed, hps, List.length_map, DependentRenaming.freshVariables]
  · change expr ρ src.type = DependentTelescope.foralls (ps.map (expr ρ))
      (DependentTelescope.foralls (f.indices.map (expr ρ)) (.sort f.level))
    rw [ht, DependentRenaming.foralls, DependentRenaming.foralls]
    rfl

theorem constructor_matches {U idx : Nat} {ps : List VExpr} {src : VConstVal}
    {c : MutualHeaders.Constructor} (h : ConstructorMatches U ps idx src c) :
    ConstructorMatches U (ps.map (expr ρ)) idx (AdmissionRenaming.constVal ρ src) (constructor ρ c) := by
  obtain ⟨hi, hn, hu, ht⟩ := h
  refine ⟨hi, congrArg ρ hn, hu, ?_⟩
  change expr ρ src.type = DependentTelescope.foralls (ps.map (expr ρ)) (expr ρ c.type)
  rw [ht, DependentRenaming.foralls]

theorem constructors_match {U idx : Nat} {ps : List VExpr} {srcs : List VConstVal}
    {cs : List MutualHeaders.Constructor} (h : List.Forall₂ (ConstructorMatches U ps idx) srcs cs) :
    List.Forall₂ (ConstructorMatches U (ps.map (expr ρ)) idx)
      (srcs.map (AdmissionRenaming.constVal ρ)) (cs.map (constructor ρ)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (constructor_matches ρ h) ih

theorem groups_match {U idx : Nat} {ps : List VExpr} {srcs : List VInductiveType} {gs : List Group}
    (h : GroupsMatch U ps idx srcs gs) :
    GroupsMatch U (ps.map (expr ρ)) idx (srcs.map (AdmissionRenaming.inductiveType ρ)) (gs.map (group ρ)) := by
  induction srcs generalizing idx gs with
  | nil => cases gs <;> trivial
  | cons src srcs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs => exact ⟨family_matches ρ h.1, constructors_match ρ h.2.1, ih h.2.2⟩

/-- Successful parsing commutes with a permutation of all declared and referenced names. -/
theorem parse {d : VInductDecl} {b : Block} (h : InductiveSourceParser.parse d = some b) :
    InductiveSourceParser.parse (AdmissionRenaming.inductDecl ρ d) = some (block ρ b) := by
  obtain ⟨hp, hne, hg⟩ := parse_sound h
  apply parse_complete
  · simpa only [block, AdmissionRenaming.inductDecl, List.length_map] using hp
  · simpa [AdmissionRenaming.inductDecl] using hne
  · exact groups_match ρ hg

theorem family_headers (d : VInductDecl) :
    InductiveSourceHeaders.families (AdmissionRenaming.inductDecl ρ d) =
      (InductiveSourceHeaders.families d).map (fun h => (ρ h.1, constant ρ h.2)) := by
  simp only [InductiveSourceHeaders.families, AdmissionRenaming.inductDecl,
    AdmissionRenaming.inductiveType, AdmissionRenaming.constVal, constant, List.map_map, Function.comp_def]

theorem constructor_headers (d : VInductDecl) :
    InductiveSourceHeaders.constructors (AdmissionRenaming.inductDecl ρ d) =
      (InductiveSourceHeaders.constructors d).map (fun h => (ρ h.1, constant ρ h.2)) := by
  simp only [InductiveSourceHeaders.constructors, AdmissionRenaming.inductDecl,
    List.flatMap_map, List.map_flatMap, Function.comp_def, AdmissionRenaming.inductiveType,
    AdmissionRenaming.constVal, constant, List.map_map]

end VibeMath.Research.InductiveRenaming
