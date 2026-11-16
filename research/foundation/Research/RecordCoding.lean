import Research.ExprComputability
import Research.FiniteCertificates

/-! Effective encodings of nonrecursive records used by proof certificates. -/

open Lean4Lean

namespace VibeMath.Research.RecordCoding

open CoreSteps

/-- Represent `VConstant` as `Nat × VExpr`, using the field layout `(c.uvars, c.type)`. The inverse
reconstructs the original value. -/
def constantEquivalence : VConstant ≃ Nat × VExpr where
  toFun c := (c.uvars, c.type)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableVConstant : Primcodable VConstant := Primcodable.ofEquiv _ constantEquivalence

/-- Represent `VDefEq` as `Nat × VExpr × VExpr × VExpr`, using the field layout `(d.uvars, d.lhs,
d.rhs, d.type)`. The inverse reconstructs the original value. -/
def equationEquivalence : VDefEq ≃ Nat × VExpr × VExpr × VExpr where
  toFun d := (d.uvars, d.lhs, d.rhs, d.type)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableVDefEq : Primcodable VDefEq := Primcodable.ofEquiv _ equationEquivalence

/-- Represent `Judgment` as `Nat × List VExpr × VExpr × VExpr × VExpr`, using the field layout
`(j.universes, j.context, j.lhs, j.rhs, j.type)`. The inverse reconstructs the original value. -/
def judgmentEquivalence : Judgment ≃ Nat × List VExpr × VExpr × VExpr × VExpr where
  toFun j := (j.universes, j.context, j.lhs, j.rhs, j.type)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Judgment := Primcodable.ofEquiv _ judgmentEquivalence

/-- Encode a constant object by the left branch containing its name/header pair, and an equation
object by the right branch containing its equation. -/
def objectEquivalence : VObject ≃ (Lean.Name × VConstant) ⊕ VDefEq where
  toFun
    | .const n c => .inl (n, c)
    | .defeq d => .inr d
  invFun
    | .inl (n, c) => .const n c
    | .inr d => .defeq d
  left_inv o := by cases o <;> rfl
  right_inv p := by cases p <;> rfl

instance instPrimcodableVObject : Primcodable VObject := Primcodable.ofEquiv _ objectEquivalence

theorem constant_data_primrec : Primrec constantEquivalence := Primrec.of_equiv
theorem equation_data_primrec : Primrec equationEquivalence := Primrec.of_equiv
theorem judgment_data_primrec : Primrec judgmentEquivalence := Primrec.of_equiv
theorem object_data_primrec : Primrec objectEquivalence := Primrec.of_equiv

theorem constant_uvars_primrec : Primrec VConstant.uvars := Primrec.fst.comp constant_data_primrec
theorem constant_type_primrec : Primrec VConstant.type := Primrec.snd.comp constant_data_primrec
theorem equation_uvars_primrec : Primrec VDefEq.uvars := Primrec.fst.comp equation_data_primrec
theorem equation_lhs_primrec : Primrec VDefEq.lhs := Primrec.fst.comp (Primrec.snd.comp equation_data_primrec)
theorem equation_rhs_primrec : Primrec VDefEq.rhs :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp equation_data_primrec))
theorem equation_type_primrec : Primrec VDefEq.type :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp equation_data_primrec))

theorem judgment_mk_primrec : Primrec judgmentEquivalence.symm := Primrec.of_equiv_symm

theorem object_const_primrec : Primrec₂ VObject.const :=
  Primrec.of_equiv_symm.comp (Primrec.sumInl.comp Primrec.id)

theorem object_defeq_primrec : Primrec VObject.defeq := Primrec.of_equiv_symm.comp Primrec.sumInr

theorem sum_cases_primrec {α β γ σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
    {f : α → β → σ} {g : α → γ → σ} (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ (fun a (s : β ⊕ γ) => s.elim (f a) (g a)) :=
  Primrec.sumCasesOn Primrec.snd
    (hf.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (hg.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)

theorem object_cases_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (c : α → Lean.Name × VConstant → σ) (d : α → VDefEq → σ)
    (hc : Primrec₂ c) (hd : Primrec₂ d) :
    Primrec₂ (fun a (o : VObject) => match o with
      | .const n ci => c a (n, ci)
      | .defeq df => d a df) := by
  apply ((sum_cases_primrec hc hd).comp Primrec.fst
    (object_data_primrec.comp Primrec.snd)).of_eq
  rintro ⟨a, o⟩
  cases o <;> rfl

end VibeMath.Research.RecordCoding
