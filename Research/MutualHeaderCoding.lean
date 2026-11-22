import Research.MutualHeaderGeneration
import Research.MutualMotiveComputability
import Research.DependentCoding

/-! Lossless effective coding of arbitrary indexed family and constructor inputs. -/

open Lean4Lean

namespace VibeMath.Research.MutualHeaderCoding

open MutualHeaders

/-- Lossless tuple encoding of `Indexed`. -/
def indexedEquivalence : Indexed ≃ Lean.Name × List VLevel × List VExpr × List VExpr × VLevel where
  toFun p := (p.name, (p.levels, (p.parameters, (p.indices, p.level))))
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableIndexed : Primcodable Indexed := Primcodable.ofEquiv _ indexedEquivalence

theorem indexed_name_primrec : Primrec Indexed.name := Primrec.fst.comp (Primrec.of_equiv)
theorem indexed_levels_primrec : Primrec Indexed.levels := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv))
theorem indexed_parameters_primrec : Primrec Indexed.parameters := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv)))
theorem indexed_indices_primrec : Primrec Indexed.indices := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))))
theorem indexed_level_primrec : Primrec Indexed.level := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))))

/-- Lossless tuple encoding of `Constructor`. -/
def constructorEquivalence : Constructor ≃ Nat × Lean.Name × VExpr where
  toFun p := (p.familyIndex, (p.name, p.type))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableConstructor : Primcodable Constructor := Primcodable.ofEquiv _ constructorEquivalence

theorem constructor_familyIndex_primrec : Primrec Constructor.familyIndex := Primrec.fst.comp (Primrec.of_equiv)
theorem constructor_name_primrec : Primrec Constructor.name := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv))
theorem constructor_type_primrec : Primrec Constructor.type := Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem indexed_name {f : α → Indexed} (hf : Primrec f) :
    Primrec (fun x => (f x).name) := indexed_name_primrec.comp hf
@[primrec] theorem indexed_levels {f : α → Indexed} (hf : Primrec f) :
    Primrec (fun x => (f x).levels) := indexed_levels_primrec.comp hf
@[primrec] theorem indexed_parameters {f : α → Indexed} (hf : Primrec f) :
    Primrec (fun x => (f x).parameters) := indexed_parameters_primrec.comp hf
@[primrec] theorem indexed_indices {f : α → Indexed} (hf : Primrec f) :
    Primrec (fun x => (f x).indices) := indexed_indices_primrec.comp hf
@[primrec] theorem indexed_level {f : α → Indexed} (hf : Primrec f) :
    Primrec (fun x => (f x).level) := indexed_level_primrec.comp hf

@[primrec] theorem indexed_mk {f0 : α → Lean.Name} {f1 : α → List VLevel} {f2 : α → List VExpr} {f3 : α → List VExpr} {f4 : α → VLevel}
    (hf0 : Primrec f0) (hf1 : Primrec f1) (hf2 : Primrec f2) (hf3 : Primrec f3) (hf4 : Primrec f4) :
    Primrec (fun x => Indexed.mk (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) :=
  (Primrec.of_equiv_symm (e := indexedEquivalence)).comp (hf0.pair (hf1.pair (hf2.pair (hf3.pair (hf4)))))

@[primrec] theorem constructor_familyIndex {f : α → Constructor} (hf : Primrec f) :
    Primrec (fun x => (f x).familyIndex) := constructor_familyIndex_primrec.comp hf
@[primrec] theorem constructor_name {f : α → Constructor} (hf : Primrec f) :
    Primrec (fun x => (f x).name) := constructor_name_primrec.comp hf
@[primrec] theorem constructor_type {f : α → Constructor} (hf : Primrec f) :
    Primrec (fun x => (f x).type) := constructor_type_primrec.comp hf

@[primrec] theorem constructor_mk {f0 : α → Nat} {f1 : α → Lean.Name} {f2 : α → VExpr}
    (hf0 : Primrec f0) (hf1 : Primrec f1) (hf2 : Primrec f2) :
    Primrec (fun x => Constructor.mk (f0 x) (f1 x) (f2 x)) :=
  (Primrec.of_equiv_symm (e := constructorEquivalence)).comp (hf0.pair (hf1.pair (hf2)))

end Rules

end VibeMath.Research.MutualHeaderCoding
