import Research.EnvironmentRenaming
import Lean4Lean.Theory.VDecl

/-! Pure declaration renaming, independent of the available admission rules. -/

open Lean4Lean

namespace VibeMath.Research.AdmissionRenaming

open ConstantRenaming

variable (ρ : Equiv.Perm Lean.Name)

/-- Rename a declaration's own constant name and every constant in its type, preserving universe parameters. -/
def constVal (ci : VConstVal) : VConstVal :=
  { name := ρ ci.name, uvars := ci.uvars, type := expr ρ ci.type }

/-- Rename a definition's header and body with the same constant-name map. -/
def defVal (ci : VDefVal) : VDefVal :=
  { toVConstVal := constVal ρ ci.toVConstVal, value := expr ρ ci.value }

/-- Rename an inductive type's header and all its constructor headers. -/
def inductiveType (ci : VInductiveType) : VInductiveType :=
  { toVConstVal := constVal ρ ci.toVConstVal, ctors := ci.ctors.map (constVal ρ) }

/-- Rename all declared names and references in a complete mutual source block. -/
def inductDecl (d : VInductDecl) : VInductDecl := { d with types := d.types.map (inductiveType ρ) }

/-- Rename all constant references and declared names throughout a declaration. -/
def declaration : VDecl → VDecl
  | .axiom ci => .axiom (constVal ρ ci)
  | .def ci => .def (defVal ρ ci)
  | .opaque ci => .opaque (defVal ρ ci)
  | .example ci => .example (defVal ρ ci)
  | .quot => .quot
  | .induct d => .induct { d with types := d.types.map (inductiveType ρ) }
  | .mutualDef ds => .mutualDef (ds.map (defVal ρ))

/-- Generated recursor names stay attached to the corresponding renamed source family. -/
def RespectsRecursors : VDecl → Prop
  | .induct d => ∀ t ∈ d.types, ρ (.str t.name "rec") = .str (ρ t.name) "rec"
  | _ => True

end VibeMath.Research.AdmissionRenaming
