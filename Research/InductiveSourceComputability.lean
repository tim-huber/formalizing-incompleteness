import Research.InductiveSourceParser
import Research.TelescopeParsingComputability
import Research.MutualHeaderComputability
import Research.DeclarationCoding

/-! The complete normalized source-declaration parser is primitive recursive. -/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceParser

open DeclarationCoding MutualHeaderCoding DependentTelescope

section Projections
variable {α : Type*} [Primcodable α]

@[primrec] theorem sourceConstant {f : α → VConstVal} (h : Primrec f) :
    Primrec (fun a => (f a).toVConstant) := const_constant_primrec.comp h
@[primrec] theorem sourceName {f : α → VConstVal} (h : Primrec f) :
    Primrec (fun a => (f a).name) := const_name_primrec.comp h
@[primrec] theorem familyConstant {f : α → VInductiveType} (h : Primrec f) :
    Primrec (fun a => (f a).toVConstVal) :=
  (Primrec.fst.comp inductive_data_primrec).comp h
@[primrec] theorem familyConstructors {f : α → VInductiveType} (h : Primrec f) :
    Primrec (fun a => (f a).ctors) := (Primrec.snd.comp inductive_data_primrec).comp h
@[primrec] theorem declarationUniverses {f : α → VInductDecl} (h : Primrec f) :
    Primrec (fun a => (f a).uvars) := (Primrec.fst.comp induct_data_primrec).comp h
@[primrec] theorem declarationParameters {f : α → VInductDecl} (h : Primrec f) :
    Primrec (fun a => (f a).nparams) := (Primrec.fst.comp (Primrec.snd.comp induct_data_primrec)).comp h
@[primrec] theorem declarationTypes {f : α → VInductDecl} (h : Primrec f) :
    Primrec (fun a => (f a).types) := (Primrec.snd.comp (Primrec.snd.comp induct_data_primrec)).comp h

end Projections

theorem family_primrec : Primrec (fun p : Nat × List VExpr × VInductiveType =>
    family p.1 p.2.1 p.2.2) := by
  have hparams : Primrec VLevel.params :=
    Primrec.list_map Primrec.list_range (LevelCoding.param_primrec.comp₂ Primrec₂.right)
  unfold family
  apply Primrec.ite (Primrec.eq.comp (by primrec) Primrec.fst)
  · apply Primrec.option_bind (TelescopeParsing.strip_primrec.comp (by primrec) (by primrec))
    apply Primrec.option_bind (TelescopeParsing.signature_primrec.comp Primrec.snd)
    apply Primrec.option_some.comp
    exact indexed_mk (by primrec) (hparams.comp (by primrec))
      (freshVariables_primrec.comp (by primrec)) (by primrec) (by primrec)
  · exact Primrec.const none

theorem constructor_primrec : Primrec (fun p : Nat × List VExpr × Nat × VConstVal =>
    constructor p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold constructor
  apply Primrec.ite (Primrec.eq.comp (by primrec) Primrec.fst)
  · apply Primrec.option_bind (TelescopeParsing.strip_primrec.comp (by primrec) (by primrec))
    apply Primrec.option_some.comp
    exact constructor_mk (by primrec) (by primrec) Primrec.snd
  · exact Primrec.const none

theorem constructors_primrec : Primrec (fun p : Nat × List VExpr × Nat × List VConstVal =>
    constructors p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hj : Primrec (fun p : (Nat × List VExpr × Nat) × VConstVal ×
      Option (List MutualHeaders.Constructor) => do
        let c ← constructor p.1.1 p.1.2.1 p.1.2.2 p.2.1
        let cs ← p.2.2
        pure (c :: cs)) := by
    have ha : Primrec (fun p : (Nat × List VExpr × Nat) × VConstVal ×
        Option (List MutualHeaders.Constructor) => (p.1.1, p.1.2.1, p.1.2.2, p.2.1)) := by primrec
    apply Primrec.option_bind (constructor_primrec.comp ha)
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.run_primrec
    (fun (s : Nat × List VExpr × Nat) (_ : VConstVal) => s)
    (fun _ => some ([] : List MutualHeaders.Constructor))
    (fun s src result => do
      let c ← constructor s.1 s.2.1 s.2.2 src
      let cs ← result
      pure (c :: cs)) (by primrec) (Primrec.const _) hj
  have hs : Primrec (fun p : Nat × List VExpr × Nat × List VConstVal =>
      (p.1, p.2.1, p.2.2.1)) := by primrec
  apply (h.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hs).of_eq
  rintro ⟨U, ps, idx, cs⟩
  induction cs <;> simp only [ListStateRecursion.run, constructors, *]

theorem groups_primrec : Primrec (fun p : Nat × List VExpr × Nat × List VInductiveType =>
    groups p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hj : Primrec (fun p : (Nat × List VExpr × Nat) × VInductiveType × Option (List Group) => do
      let f ← family p.1.1 p.1.2.1 p.2.1
      let cs ← constructors p.1.1 p.1.2.1 p.1.2.2 p.2.1.ctors
      let gs ← p.2.2
      pure ((f, cs) :: gs)) := by
    have ha : Primrec (fun p : (Nat × List VExpr × Nat) × VInductiveType × Option (List Group) =>
        (p.1.1, p.1.2.1, p.2.1)) := by primrec
    apply Primrec.option_bind (family_primrec.comp ha)
    have hc : Primrec (fun p : ((Nat × List VExpr × Nat) × VInductiveType × Option (List Group)) ×
        MutualHeaders.Indexed => (p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.1.2.1.ctors)) :=
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
            (familyConstructors (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
    apply Primrec.option_bind (constructors_primrec.comp hc)
    apply Primrec.option_bind (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    exact Primrec.option_some.comp
      (Primrec.list_cons.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have h := ListStateRecursion.run_primrec
    (fun (s : Nat × List VExpr × Nat) (_ : VInductiveType) => (s.1, s.2.1, s.2.2 + 1))
    (fun _ => some ([] : List Group))
    (fun s src result => do
      let f ← family s.1 s.2.1 src
      let cs ← constructors s.1 s.2.1 s.2.2 src.ctors
      let gs ← result
      pure ((f, cs) :: gs)) (by primrec) (Primrec.const _) hj
  have hs : Primrec (fun p : Nat × List VExpr × Nat × List VInductiveType =>
      (p.1, p.2.1, p.2.2.1)) := by primrec
  apply (h.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hs).of_eq
  rintro ⟨U, ps, idx, ts⟩
  induction ts generalizing idx <;> simp only [ListStateRecursion.run, groups, *]

/-- Full declaration parsing, including every source family and constructor, is effective. -/
theorem parse_primrec : Primrec parse := by
  unfold parse
  apply Primrec.option_bind (Primrec.list_head?.comp (declarationTypes Primrec.id))
  apply Primrec.option_bind (TelescopeParsing.signature_primrec.comp (by primrec))
  apply Primrec.ite (Primrec.nat_le.comp (by primrec) (by primrec))
  · dsimp only
    have hg : Primrec (fun p : (VInductDecl × VInductiveType) × (List VExpr × VLevel) =>
        (p.1.1.uvars, p.2.1.take p.1.1.nparams, 0, p.1.1.types)) :=
      (declarationUniverses (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.list_take.comp (declarationParameters (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.const 0).pair (declarationTypes (Primrec.fst.comp Primrec.fst))))
    apply Primrec.option_bind (groups_primrec.comp hg)
    apply Primrec.option_some.comp
    exact (Primrec.list_take.comp
      (declarationParameters (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd
  · exact Primrec.const none

end VibeMath.Research.InductiveSourceParser
