import Research.InductiveRecursorInputs
import Research.InductiveSourceComputability

/-! Effective derivation of all recursor inputs from parsed source declarations. -/

open Lean4Lean

namespace VibeMath.Research

open MutualHeaders MutualHeaderCoding InductiveSourceParser

theorem MutualHeaders.Indexed.instL_primrec : Primrec₂ Indexed.instL := by
  unfold Indexed.instL
  exact indexed_mk (indexed_name Primrec.fst)
    (Primrec.list_map (indexed_levels Primrec.fst)
      (LevelCoding.inst_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
    (Primrec.list_map (indexed_parameters Primrec.fst)
      (ExprCoding.instL_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
    (Primrec.list_map (indexed_indices Primrec.fst)
      (ExprCoding.instL_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
    (LevelCoding.inst_primrec.comp Primrec.snd (indexed_level Primrec.fst))

theorem MutualHeaders.Constructor.instL_primrec : Primrec₂ MutualHeaders.Constructor.instL := by
  unfold Constructor.instL
  exact constructor_mk (constructor_familyIndex Primrec.fst) (constructor_name Primrec.fst)
    (ExprCoding.instL_primrec.comp Primrec.snd (constructor_type Primrec.fst))

namespace InductiveRecursorInputs

theorem universes_primrec : Primrec₂ universes := by unfold universes; primrec

theorem levels_primrec : Primrec₂ levels := by
  unfold levels
  apply Primrec.list_map (Primrec.list_range.comp Primrec.fst)
  exact (LevelCoding.param_primrec.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)))).to₂

theorem elimination_primrec : Primrec elimination :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const (VLevel.param 0)) (Primrec.const VLevel.zero)

/-- Original universe count and the checked large-elimination flag. -/
abbrev Settings := Nat × Bool

theorem parameters_primrec : Primrec (fun p : Settings × Block => parameters p.1.1 p.1.2 p.2) := by
  unfold parameters
  apply Primrec.list_map (Primrec.fst.comp Primrec.snd)
  exact (ExprCoding.instL_primrec.comp
    (levels_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd).to₂

theorem entries_primrec : Primrec (fun p : Settings × Block => entries p.1.1 p.1.2 p.2) := by
  have hparams : Primrec VLevel.params :=
    Primrec.list_map Primrec.list_range (LevelCoding.param_primrec.comp₂ Primrec₂.right)
  have hrow : Primrec (fun p : (Settings × Block) × Group =>
      (p.2.1.instL (levels p.1.1.1 p.1.1.2), Lean.Name.str p.2.1.name "rec",
        VLevel.params (universes p.1.1.1 p.1.1.2))) :=
    (Indexed.instL_primrec.comp (Primrec.fst.comp Primrec.snd)
      (levels_primrec.comp (by primrec) (by primrec))).pair
      ((NameCoding.str_primrec.comp (indexed_name (Primrec.fst.comp Primrec.snd)) (Primrec.const "rec")).pair
        (hparams.comp (universes_primrec.comp (by primrec) (by primrec))))
  exact Primrec.list_map (Primrec.snd.comp Primrec.snd) hrow.to₂

theorem constructors_primrec : Primrec (fun p : Settings × Block => constructors p.1.1 p.1.2 p.2) := by
  unfold constructors
  apply Primrec.list_map (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp₂ Primrec₂.right))
  exact (Constructor.instL_primrec.comp Primrec.snd
    (levels_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂

end InductiveRecursorInputs

end VibeMath.Research
