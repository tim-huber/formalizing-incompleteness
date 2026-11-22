import Research.MutualEquationRenaming
import Research.InductiveRecursorInputs

/-! Source-derived recursor inputs commute with name permutations that respect
the kernel's derived recursor names. Universe instantiation remains unchanged. -/

open Lean4Lean

namespace VibeMath.Research.InductiveRenaming

open ConstantRenaming MutualHeaders InductiveSourceParser InductiveRecursorInputs

variable (ρ : Equiv.Perm Lean.Name)

theorem indexed_instL (f : Indexed) (us : List VLevel) :
    (indexed ρ f).instL us = indexed ρ (f.instL us) := by
  simp only [Indexed.instL, indexed, List.map_map, Function.comp_def, ConstantRenaming.instL]

theorem constructor_instL (c : Constructor) (us : List VLevel) :
    (constructor ρ c).instL us = constructor ρ (c.instL us) := by
  simp only [Constructor.instL, constructor, ConstantRenaming.instL]

theorem input_parameters (U : Nat) (large : Bool) (b : Block) :
    parameters U large (block ρ b) = (parameters U large b).map (expr ρ) := by
  simp only [parameters, block, List.map_map, Function.comp_def, ConstantRenaming.instL]

theorem input_constructors (U : Nat) (large : Bool) (b : Block) :
    InductiveRecursorInputs.constructors U large (block ρ b) =
      (InductiveRecursorInputs.constructors U large b).map (constructor ρ) := by
  simp only [InductiveRecursorInputs.constructors, block, group, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def, constructor_instL]

/-- The source block keeps each generated recursor attached to its renamed family. -/
def RespectsSourceRecursors (b : Block) : Prop :=
  ∀ g ∈ b.2, ρ (.str g.1.name "rec") = .str (ρ g.1.name) "rec"

theorem respects_source {d : VInductDecl} {b : Block} (hp : InductiveSourceParser.parse d = some b)
    (hr : AdmissionRenaming.RespectsRecursors ρ (.induct d)) : RespectsSourceRecursors ρ b := by
  intro g hg
  have hn : g.1.name ∈ d.types.map (fun src => src.name) := by
    rw [← (parse_sound hp).2.2.names]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  obtain ⟨src, hs, he⟩ := List.mem_map.mp hn
  rw [← he]
  exact hr src hs

theorem input_entries (U : Nat) (large : Bool) {b : Block} (hr : RespectsSourceRecursors ρ b) :
    entries U large (block ρ b) = (entries U large b).map (entry ρ) := by
  simp only [entries, block, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro g hg
  simp only [group, entry, indexed_instL, recursor, indexed_name, hr g hg]

end VibeMath.Research.InductiveRenaming
