import Foundation.Vorspiel.Computability.Primrec
import Lean.Data.Name

/-!
Explicit effective encodings for Unicode characters, strings, and Lean names.
Names are represented by their actual string/numeral components, in reverse
order; this does not restrict declarations to an ASCII-only name language.
-/

namespace VibeMath.Research.NameCoding

theorem validChar_primrec : PrimrecPred Char.isValidCharNat := by
  unfold Char.isValidCharNat
  exact (Primrec.nat_lt.comp Primrec.id (Primrec.const 0xd800)).or
    ((Primrec.nat_lt.comp (Primrec.const 0xdfff) Primrec.id).and
      (Primrec.nat_lt.comp Primrec.id (Primrec.const 0x110000)))

instance instPrimcodableValidChar : Primcodable {n : Nat // Char.isValidCharNat n} :=
  Primcodable.subtype validChar_primrec

/-- Represent `Char` as `{n : Nat // Char.isValidCharNat n}`, using the field layout `⟨c.toNat,
c.valid⟩`. The inverse reconstructs the original value. -/
def charEquivalence : Char ≃ {n : Nat // Char.isValidCharNat n} where
  toFun c := ⟨c.toNat, c.valid⟩
  invFun n := ⟨UInt32.ofNatLT n.1 (Char.isValidUInt32 n.1 n.2),
    Char.isValidChar_of_isValidCharNat n.1 n.2⟩
  left_inv _ := Char.toNat_inj.mp rfl
  right_inv _ := Subtype.ext rfl

instance instPrimcodableChar : Primcodable Char := Primcodable.ofEquiv _ charEquivalence

/-- Identify a string with its Unicode character list, preserving character order in both
directions. -/
def stringEquivalence : String ≃ List Char where
  toFun := String.toList
  invFun := String.ofList
  left_inv _ := String.ofList_toList
  right_inv _ := String.toList_ofList

instance instPrimcodableString : Primcodable String := Primcodable.ofEquiv _ stringEquivalence

/-- Flatten a Lean name into tagged string/numeral components in reverse order; the anonymous name
becomes the empty list. -/
def parts : Lean.Name → List (String ⊕ Nat)
  | .anonymous => []
  | .str n s => .inl s :: parts n
  | .num n i => .inr i :: parts n

/-- Reconstruct a Lean name from its reverse-order tagged component list. -/
def ofParts : List (String ⊕ Nat) → Lean.Name
  | [] => .anonymous
  | .inl s :: ns => .str (ofParts ns) s
  | .inr i :: ns => .num (ofParts ns) i

@[simp] theorem ofParts_parts (n : Lean.Name) : ofParts (parts n) = n := by
  induction n <;> simp [parts, ofParts, *]

@[simp] theorem parts_ofParts (ns : List (String ⊕ Nat)) : parts (ofParts ns) = ns := by
  induction ns with
  | nil => rfl
  | cons s ns ih => cases s <;> simp [parts, ofParts, ih]

/-- The lossless list representation used to give Lean names a primitive-recursive encoding. -/
def nameEquivalence : Lean.Name ≃ List (String ⊕ Nat) :=
  ⟨parts, ofParts, ofParts_parts, parts_ofParts⟩

instance instPrimcodableName : Primcodable Lean.Name := Primcodable.ofEquiv _ nameEquivalence

theorem parts_primrec : Primrec parts := Primrec.of_equiv

theorem ofParts_primrec : Primrec ofParts := Primrec.of_equiv_symm

theorem str_primrec : Primrec₂ Lean.Name.str := by
  apply (Primrec.of_equiv_iff nameEquivalence).mp
  change Primrec (fun p : Lean.Name × String => Sum.inl p.2 :: parts p.1)
  exact Primrec.list_cons.comp (Primrec.sumInl.comp Primrec.snd) (parts_primrec.comp Primrec.fst)

theorem num_primrec : Primrec₂ Lean.Name.num := by
  apply (Primrec.of_equiv_iff nameEquivalence).mp
  change Primrec (fun p : Lean.Name × Nat => Sum.inr p.2 :: parts p.1)
  exact Primrec.list_cons.comp (Primrec.sumInr.comp Primrec.snd) (parts_primrec.comp Primrec.fst)

end VibeMath.Research.NameCoding
