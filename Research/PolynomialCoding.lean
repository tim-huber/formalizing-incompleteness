import Research.PolynomialChecker
import Research.GeneratedPackageComputability
import Research.DeclarationCoding

/-! Lossless primitive-recursive encodings of polynomial signatures and generated bodies. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialCoding

open PolynomialConstructors PolynomialAdmission GeneratedEquations RecordCoding DeclarationCoding

/-- The two positive field forms are encoded by one Boolean. -/
def fieldEquivalence : Field ≃ Bool where
  toFun | .parameter => false | .recursive => true
  invFun | false => .parameter | true => .recursive
  left_inv f := by cases f <;> rfl
  right_inv b := by cases b <;> rfl

instance instPrimcodableField : Primcodable Field := Primcodable.ofEquiv _ fieldEquivalence

/-- Constructor descriptions consist of a name and an arbitrary finite field list. -/
def constructorEquivalence : Constructor ≃ Lean.Name × List Field where
  toFun c := (c.name, c.fields)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableConstructor : Primcodable Constructor :=
  Primcodable.ofEquiv _ constructorEquivalence

/-- Signatures retain every constructor and field description. -/
def schemaEquivalence : Schema ≃ Lean.Name × List Constructor where
  toFun s := (s.typeName, s.constructors)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSchema : Primcodable Schema := Primcodable.ofEquiv _ schemaEquivalence

/-- Equation bodies retain both terms and their shared type. -/
def bodyEquivalence : Body ≃ VExpr × VExpr × VExpr where
  toFun b := (b.lhs, b.rhs, b.type)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableBody : Primcodable Body := Primcodable.ofEquiv _ bodyEquivalence

theorem constructor_name_primrec : Primrec Constructor.name := Primrec.fst.comp Primrec.of_equiv
theorem constructor_fields_primrec : Primrec Constructor.fields := Primrec.snd.comp Primrec.of_equiv
theorem schema_name_primrec : Primrec Schema.typeName := Primrec.fst.comp Primrec.of_equiv
theorem schema_constructors_primrec : Primrec Schema.constructors := Primrec.snd.comp Primrec.of_equiv
theorem body_lhs_primrec : Primrec Body.lhs := Primrec.fst.comp Primrec.of_equiv
theorem body_rhs_primrec : Primrec Body.rhs := Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)
theorem body_type_primrec : Primrec Body.type := Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)

section Rules
variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem field_cases {f : α → Field} {g h : α → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => match f a with | .parameter => g a | .recursive => h a) := by
  apply (Primrec.ite (Primrec.eq.comp hf (Primrec.const Field.parameter)) hg hh).of_eq
  intro a
  cases f a <;> rfl

@[primrec] theorem constructor_name {f : α → Constructor} (hf : Primrec f) :
    Primrec (fun a => (f a).name) := constructor_name_primrec.comp hf
@[primrec] theorem constructor_fields {f : α → Constructor} (hf : Primrec f) :
    Primrec (fun a => (f a).fields) := constructor_fields_primrec.comp hf
@[primrec] theorem schema_name {f : α → Schema} (hf : Primrec f) :
    Primrec (fun a => (f a).typeName) := schema_name_primrec.comp hf
@[primrec] theorem schema_constructors {f : α → Schema} (hf : Primrec f) :
    Primrec (fun a => (f a).constructors) := schema_constructors_primrec.comp hf
@[primrec] theorem body_lhs {f : α → Body} (hf : Primrec f) :
    Primrec (fun a => (f a).lhs) := body_lhs_primrec.comp hf
@[primrec] theorem body_rhs {f : α → Body} (hf : Primrec f) :
    Primrec (fun a => (f a).rhs) := body_rhs_primrec.comp hf
@[primrec] theorem body_type {f : α → Body} (hf : Primrec f) :
    Primrec (fun a => (f a).type) := body_type_primrec.comp hf

@[primrec] theorem constructor_mk {f : α → Lean.Name} {g : α → List Field}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Constructor.mk (f a) (g a)) :=
  (Primrec.of_equiv_symm (e := constructorEquivalence)).comp (hf.pair hg)
@[primrec] theorem schema_mk {f : α → Lean.Name} {g : α → List Constructor}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Schema.mk (f a) (g a)) :=
  (Primrec.of_equiv_symm (e := schemaEquivalence)).comp (hf.pair hg)
@[primrec] theorem body_mk {f g h : α → VExpr} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => Body.mk (f a) (g a) (h a)) :=
  (Primrec.of_equiv_symm (e := bodyEquivalence)).comp (hf.pair (hg.pair hh))

@[primrec] theorem constant_mk {f : α → Nat} {g : α → VExpr}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => VConstant.mk (f a) (g a)) :=
  (Primrec.of_equiv_symm (e := constantEquivalence)).comp (hf.pair hg)
@[primrec] theorem equation_mk {f : α → Nat} {g h i : α → VExpr}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hi : Primrec i) :
    Primrec (fun a => VDefEq.mk (f a) (g a) (h a) (i a)) :=
  (Primrec.of_equiv_symm (e := equationEquivalence)).comp (hf.pair (hg.pair (hh.pair hi)))
@[primrec] theorem constVal_mk {f : α → Lean.Name} {g : α → VConstant}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ({ g a with name := f a } : VConstVal)) :=
  (Primrec.of_equiv_symm (e := constValEquivalence)).comp (hf.pair hg)
@[primrec] theorem inductive_mk {f : α → VConstVal} {g : α → List VConstVal}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ({ f a with ctors := g a } : VInductiveType)) :=
  (Primrec.of_equiv_symm (e := inductiveTypeEquivalence)).comp (hf.pair hg)
@[primrec] theorem induct_mk {f g : α → Nat} {h : α → List VInductiveType}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => VInductDecl.mk (f a) (g a) (h a)) :=
  (Primrec.of_equiv_symm (e := inductDeclEquivalence)).comp (hf.pair (hg.pair hh))

@[primrec] theorem body_bind {f : α → VExpr} {g : α → Body} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (g a).bind (f a)) := by unfold Body.bind; primrec
@[primrec] theorem body_close {f : α → Nat} {g : α → Body} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (g a).close (f a)) := by unfold Body.close; primrec

end Rules

end VibeMath.Research.PolynomialCoding
