import Research.UnaryInductiveChecker
import Research.GeneratedPackageComputability
import Research.DeclarationCoding

/-! Effective generation and exact recognition of the recursive unary schema.
All syntax construction, structural comparison, and finite insertion are proved
primitive recursive, rather than assumed computable. -/

open Lean4Lean

namespace VibeMath.Research.UnaryInductiveAdmission

open RecordCoding DeclarationCoding

/-- Three explicit names; the recursor name is derived, never supplied separately. -/
def namesEquivalence : Names ≃ Lean.Name × Lean.Name × Lean.Name where
  toFun n := (n.typeName, n.zeroName, n.succName)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNames : Primcodable Names := Primcodable.ofEquiv _ namesEquivalence

theorem typeName_primrec : Primrec Names.typeName := Primrec.fst.comp Primrec.of_equiv
theorem zeroName_primrec : Primrec Names.zeroName :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)
theorem succName_primrec : Primrec Names.succName :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)
theorem recName_primrec : Primrec Names.recName :=
  NameCoding.str_primrec.comp typeName_primrec (Primrec.const "rec")

attribute [local primrec] typeName_primrec zeroName_primrec succName_primrec recName_primrec

section Rules
variable {α : Type*} [Primcodable α]

@[local primrec] theorem type_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).typeName) := typeName_primrec.comp h
@[local primrec] theorem zero_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).zeroName) := zeroName_primrec.comp h
@[local primrec] theorem succ_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).succName) := succName_primrec.comp h
@[local primrec] theorem rec_name {f : α → Names} (h : Primrec f) :
    Primrec (fun a => (f a).recName) := recName_primrec.comp h

@[local primrec] theorem constant_mk {f : α → Nat} {g : α → VExpr}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => VConstant.mk (f a) (g a)) :=
  (Primrec.of_equiv_symm (e := constantEquivalence)).comp (hf.pair hg)

@[local primrec] theorem equation_mk {f : α → Nat} {g h i : α → VExpr}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hi : Primrec i) :
    Primrec (fun a => VDefEq.mk (f a) (g a) (h a) (i a)) :=
  (Primrec.of_equiv_symm (e := equationEquivalence)).comp (hf.pair (hg.pair (hh.pair hi)))

@[local primrec] theorem constVal_mk {f : α → Lean.Name} {g : α → VConstant}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ({ g a with name := f a } : VConstVal)) :=
  (Primrec.of_equiv_symm (e := constValEquivalence)).comp (hf.pair hg)

@[local primrec] theorem inductive_mk {f : α → VConstVal} {g : α → List VConstVal}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ({ f a with ctors := g a } : VInductiveType)) :=
  (Primrec.of_equiv_symm (e := inductiveTypeEquivalence)).comp (hf.pair hg)

@[local primrec] theorem induct_mk {f g : α → Nat} {h : α → List VInductiveType}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => VInductDecl.mk (f a) (g a) (h a)) :=
  (Primrec.of_equiv_symm (e := inductDeclEquivalence)).comp (hf.pair (hg.pair hh))

theorem zeroHeader_primrec : Primrec zeroHeader := by unfold zeroHeader carrier; primrec
theorem succHeader_primrec : Primrec succHeader := by unfold succHeader carrier; primrec

theorem recHeader_primrec : Primrec recHeader := by
  unfold recHeader premises motiveType zeroPremise stepPremise carrier zero succ
  primrec

theorem zeroEquation_primrec : Primrec zeroEquation := by
  unfold zeroEquation premises premiseLambdas motiveType zeroPremise stepPremise
    recursor carrier zero succ
  primrec

theorem succEquation_primrec : Primrec succEquation := by
  unfold succEquation premises premiseLambdas motiveType zeroPremise stepPremise
    recursor carrier zero succ
  primrec

theorem declaration_primrec : Primrec declaration := by
  unfold declaration zeroHeader succHeader carrier
  primrec

attribute [local primrec] zeroHeader_primrec succHeader_primrec recHeader_primrec
  zeroEquation_primrec succEquation_primrec

/-- A package is a fixed finite list of effectively generated headers and equations. -/
theorem package_primrec : Primrec package := by
  change Primrec (fun n => GeneratedPackage.packageEquivalence.symm
    ([(n.typeName, typeHeader), (n.zeroName, zeroHeader n),
      (n.succName, succHeader n), (n.recName, recHeader n)],
      [zeroEquation n, succEquation n]))
  apply Primrec.of_equiv_symm.comp
  primrec

/-- Name extraction followed by equality of the whole encoded declaration is effective. -/
theorem recognize_primrec : Primrec recognize := by
  have ht : Primrec (fun d : VInductDecl => d.types.head?) :=
    Primrec.list_head?.comp (Primrec.snd.comp (Primrec.snd.comp induct_data_primrec))
  have hc : Primrec (fun t : VInductiveType => t.ctors) :=
    Primrec.snd.comp inductive_data_primrec
  have hn : Primrec (fun p : ((VInductDecl × VInductiveType) × VConstVal) × VConstVal =>
      (⟨p.1.1.2.name, p.1.2.name, p.2.name⟩ : Names)) :=
    (Primrec.of_equiv_symm (e := namesEquivalence)).comp
      ((const_name_primrec.comp ((Primrec.fst.comp inductive_data_primrec).comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((const_name_primrec.comp (Primrec.snd.comp Primrec.fst)).pair
        (const_name_primrec.comp Primrec.snd)))
  unfold recognize
  apply Primrec.option_bind ht
  apply Primrec.option_bind
    (Primrec.list_getElem?.comp (hc.comp Primrec.snd) (Primrec.const 0))
  apply Primrec.option_bind
    (Primrec.list_getElem?.comp (hc.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1))
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (declaration_primrec.comp hn))
    (Primrec.option_some.comp hn) (Primrec.const none)

theorem addFinite_primrec : Primrec₂ addFinite :=
  GeneratedPackage.addFinite_primrec.comp Primrec.fst (package_primrec.comp Primrec.snd)

theorem admit_primrec : Primrec₂ admit := by
  unfold admit
  apply Primrec.option_bind (recognize_primrec.comp Primrec.snd)
  exact addFinite_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

end Rules

end VibeMath.Research.UnaryInductiveAdmission
