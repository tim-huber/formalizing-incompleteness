import Research.WrapperAdmissionChecker
import Research.DeclarationCoding
import Research.ComputabilityRules

/-! Primitive-recursive generation and recognition of the exact wrapper schema.
The names have a lossless product encoding; generated syntax is built solely
from the existing primitive-recursive expression constructors. -/

open Lean4Lean

namespace VibeMath.Research.WrapperAdmission

open RecordCoding DeclarationCoding

/-- Encode the two explicit declaration names as a pair, without encoding a
separate recursor choice. Its name is determined by the type name. -/
def namesEquivalence : Names ≃ Lean.Name × Lean.Name where
  toFun n := (n.typeName, n.ctorName)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNames : Primcodable Names := Primcodable.ofEquiv _ namesEquivalence

theorem typeName_primrec : Primrec Names.typeName := Primrec.fst.comp Primrec.of_equiv
theorem ctorName_primrec : Primrec Names.ctorName := Primrec.snd.comp Primrec.of_equiv

theorem recName_primrec : Primrec Names.recName :=
  NameCoding.str_primrec.comp typeName_primrec (Primrec.const "rec")

attribute [local primrec] recName_primrec

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem type_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).typeName) := typeName_primrec.comp h
@[primrec] theorem ctor_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).ctorName) := ctorName_primrec.comp h
@[primrec] theorem rec_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).recName) := recName_primrec.comp h

@[local primrec] theorem constant_mk {f : α → Nat} {g : α → VExpr}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => VConstant.mk (f a) (g a)) :=
  (Primrec.of_equiv_symm (e := constantEquivalence)).comp (hf.pair hg)

@[local primrec] theorem equation_mk {f : α → Nat} {g h i : α → VExpr}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hi : Primrec i) :
    Primrec (fun a => VDefEq.mk (f a) (g a) (h a) (i a)) :=
  (Primrec.of_equiv_symm (e := equationEquivalence)).comp (hf.pair (hg.pair (hh.pair hi)))

theorem ctorHeader_primrec : Primrec ctorHeader := by
  unfold ctorHeader carrier
  primrec

theorem recHeader_primrec : Primrec recHeader := by
  unfold recHeader motiveType minorType carrier construct
  primrec

theorem equation_primrec : Primrec equation := by
  unfold equation ruleLambdas motiveType minorType carrier construct
  primrec

private theorem singleton_primrec {α : Type*} [Primcodable α] :
    Primrec (fun xs : List α => match xs with | [x] => some x | _ => none) := by
  have h : Primrec (fun xs : List α => if xs.length = 1 then xs.head? else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 1))
      Primrec.list_head? (Primrec.const none)
  apply h.of_eq
  intro xs
  cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> simp

/-- Recognition consists of finite record projections, singleton-list checks,
and structural equalities of effectively encoded syntax. -/
theorem recognize_primrec : Primrec recognize := by
  let one {α : Type} (xs : List α) := match xs with | [x] => some x | _ => none
  let test (d : VInductDecl) (t : VInductiveType) (c : VConstVal) : Option Names :=
    let n : Names := ⟨t.name, c.name⟩
    if d.uvars = 1 ∧ d.nparams = 1 ∧ t.uvars = 1 ∧ c.uvars = 1 ∧
      t.type = typeHeader.type ∧ c.type = (ctorHeader n).type then some n else none
  let f (d : VInductDecl) : Option Names := do
    let t ← one d.types
    let c ← one t.ctors
    test d t c
  have hd : Primrec (fun d : VInductDecl => one d.types) :=
    singleton_primrec.comp (Primrec.snd.comp (Primrec.snd.comp induct_data_primrec))
  have ht : Primrec (fun t : VInductiveType => one t.ctors) :=
    singleton_primrec.comp (Primrec.snd.comp inductive_data_primrec)
  have htest : Primrec (fun p : (VInductDecl × VInductiveType) × VConstVal =>
      test p.1.1 p.1.2 p.2) := by
    have hd : Primrec (fun p : (VInductDecl × VInductiveType) × VConstVal =>
        inductDeclEquivalence p.1.1) :=
      induct_data_primrec.comp (Primrec.fst.comp Primrec.fst)
    have ht : Primrec (fun p : (VInductDecl × VInductiveType) × VConstVal =>
        constValEquivalence p.1.2.toVConstVal) :=
      const_data_primrec.comp ((Primrec.fst.comp inductive_data_primrec).comp
        (Primrec.snd.comp Primrec.fst))
    have hc : Primrec (fun p : (VInductDecl × VInductiveType) × VConstVal =>
        constValEquivalence p.2) := const_data_primrec.comp Primrec.snd
    have hn : Primrec (fun p : (VInductDecl × VInductiveType) × VConstVal =>
        (⟨p.1.2.name, p.2.name⟩ : Names)) :=
      (Primrec.of_equiv_symm (e := namesEquivalence)).comp
        ((Primrec.fst.comp ht).pair (Primrec.fst.comp hc))
    unfold test
    apply Primrec.ite
    · exact (Primrec.eq.comp (Primrec.fst.comp hd) (Primrec.const 1)).and
        ((Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp hd)) (Primrec.const 1)).and
        ((Primrec.eq.comp (constant_uvars_primrec.comp (Primrec.snd.comp ht))
          (Primrec.const 1)).and
        ((Primrec.eq.comp (constant_uvars_primrec.comp (Primrec.snd.comp hc))
          (Primrec.const 1)).and
        ((Primrec.eq.comp (constant_type_primrec.comp (Primrec.snd.comp ht))
          (Primrec.const typeHeader.type)).and
        (Primrec.eq.comp (constant_type_primrec.comp (Primrec.snd.comp hc))
          (constant_type_primrec.comp (ctorHeader_primrec.comp hn)))))))
    · exact Primrec.option_some.comp hn
    · exact Primrec.const none
  have hf : Primrec f := by
    unfold f
    apply Primrec.option_bind hd
    apply Primrec.option_bind (ht.comp Primrec.snd)
    exact htest
  apply hf.of_eq
  intro d
  unfold f one
  cases d with
  | mk u p ts =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases ts with
      | cons _ _ => simp [recognize]
      | nil =>
        cases t with
        | mk v cs =>
          cases cs with
          | nil => rfl
          | cons c cs => cases cs <;> rfl

end Rules

end VibeMath.Research.WrapperAdmission
