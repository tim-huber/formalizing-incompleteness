import Research.AdmissionCertificates
import Research.InductiveAdmissionComputability

/-! Primitive-recursive checking and finite updates for safe declarations. -/

open Lean4Lean

namespace VibeMath.Research.AdmissionComputability

open CoreSteps RecordCoding DeclarationCoding FiniteCertificates FiniteAdmission AdmissionCertificates

theorem params_primrec : Primrec VLevel.params :=
  Primrec.list_map Primrec.list_range (LevelCoding.param_primrec.comp₂ Primrec₂.right)

section Rules
variable {α : Type*} [Primcodable α]

@[local primrec] theorem const_name {f : α → VConstVal} (h : Primrec f) :
    Primrec (fun a => (f a).name) := const_name_primrec.comp h
@[local primrec] theorem const_constant {f : α → VConstVal} (h : Primrec f) :
    Primrec (fun a => (f a).toVConstant) := const_constant_primrec.comp h
@[local primrec] theorem def_const {f : α → VDefVal} (h : Primrec f) :
    Primrec (fun a => (f a).toVConstVal) := def_const_primrec.comp h
@[local primrec] theorem def_value {f : α → VDefVal} (h : Primrec f) :
    Primrec (fun a => (f a).value) := def_value_primrec.comp h
@[local primrec] theorem params {f : α → Nat} (h : Primrec f) :
    Primrec (fun a => VLevel.params (f a)) := params_primrec.comp h
@[local primrec] theorem lookup {f : α → List VObject} {g : α → Lean.Name}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => lookupConstant (f a) (g a)) :=
  FiniteSideConditions.lookupConstant_primrec.comp hf hg

theorem toDefEq_primrec : Primrec VDefVal.toDefEq := by
  change Primrec (fun ci : VDefVal => equationEquivalence.symm
    (ci.uvars, .const ci.name (VLevel.params ci.uvars), ci.value, ci.type))
  apply Primrec.of_equiv_symm.comp
  primrec

@[local primrec] theorem def_equation {f : α → VDefVal} (h : Primrec f) :
    Primrec (fun a => (f a).toDefEq) := toDefEq_primrec.comp h

theorem addConstant_primrec : Primrec (fun p : List VObject × Lean.Name × VConstant =>
    addConstant p.1 p.2.1 p.2.2) := GeneratedPackage.addConstant_primrec

@[local primrec] theorem add_constant {f : α → List VObject} {g : α → Lean.Name}
    {h : α → VConstant} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => addConstant (f a) (g a) (h a)) :=
  addConstant_primrec.comp (hf.pair (hg.pair hh))

theorem addQuotient_primrec : Primrec addQuotient := by
  unfold addQuotient
  apply Primrec.option_bind (by primrec)
  apply Primrec.option_bind (by primrec)
  apply Primrec.option_bind (by primrec)
  apply Primrec.option_bind (by primrec)
  exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.const (VObject.defeq quotDefEq)) Primrec.snd)

@[local primrec] theorem wrapper_ctor {f : α → WrapperAdmission.Names} (h : Primrec f) :
    Primrec (fun a => WrapperAdmission.ctorHeader (f a)) :=
  WrapperAdmission.ctorHeader_primrec.comp h
@[local primrec] theorem wrapper_rec {f : α → WrapperAdmission.Names} (h : Primrec f) :
    Primrec (fun a => WrapperAdmission.recHeader (f a)) :=
  WrapperAdmission.recHeader_primrec.comp h

/-- The generated wrapper's finite update is primitive recursive, including all freshness checks. -/
theorem addWrapper_primrec : Primrec₂ WrapperAdmission.addFinite := by
  unfold WrapperAdmission.addFinite
  apply Primrec.option_bind (by primrec)
  apply Primrec.option_bind (by primrec)
  apply Primrec.option_bind (by primrec)
  exact Primrec.option_some.comp (Primrec.list_cons.comp
    (object_defeq_primrec.comp (WrapperAdmission.equation_primrec.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))) Primrec.snd)

/-- Declaration recognition followed by generated insertion is primitive recursive. -/
theorem admitWrapper_primrec : Primrec₂ WrapperAdmission.admit := by
  unfold WrapperAdmission.admit
  apply Primrec.option_bind (WrapperAdmission.recognize_primrec.comp Primrec.snd)
  exact addWrapper_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

theorem update_primrec : Primrec₂ update := by
  apply DeclarationCoding.apply_primrec update
  all_goals dsimp only [update]
  · primrec
  · apply Primrec.option_map (by primrec)
    primrec
  · primrec
  · primrec
  · exact addQuotient_primrec.comp Primrec.fst
  · exact InductiveAdmissionChecker.admit_primrec addWrapper_primrec
  · exact Primrec.const none

/-- Finite admission with normalized or converted inductive proof data is primitive recursive. -/
theorem certifiedUpdate_primrec : Primrec (fun p : (List VObject × Nat) × VDecl =>
    certifiedUpdate p.1.1 p.2 p.1.2) := by
  change Primrec₂ (fun (p : List VObject × Nat) (d : VDecl) => certifiedUpdate p.1 d p.2)
  apply DeclarationCoding.apply_primrec
  all_goals dsimp only [certifiedUpdate, update]
  · primrec
  · apply Primrec.option_map (by primrec)
    primrec
  · primrec
  · primrec
  · exact addQuotient_primrec.comp (Primrec.fst.comp Primrec.fst)
  · apply Primrec.ite
    · primrec
    · exact (InductiveAdmissionChecker.admit_primrec addWrapper_primrec).comp
        (Primrec.fst.comp Primrec.fst) Primrec.snd
    · apply Primrec.ite
      · primrec
      · have ha : Primrec (fun p : (List VObject × Nat) × VInductDecl =>
            (p.1.1, p.2, p.1.2 / 2)) :=
          (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair
            (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2)))
        have hh := NormalizedInductiveAdmission.admit_primrec.comp ha
        exact hh
      · have ha : Primrec (fun p : (List VObject × Nat) × VInductDecl =>
            (p.1.1, p.2, p.1.2 / 2 - 1)) :=
          (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair
            (Primrec.nat_sub.comp
              (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 1)))
        have hh := ConvertedInductiveAdmission.admit_primrec.comp ha
        exact hh
  · exact Primrec.const none

theorem headerJudgment_primrec : Primrec₂ headerJudgment := by
  unfold headerJudgment
  primrec

theorem bodyJudgment_primrec : Primrec bodyJudgment := by
  unfold bodyJudgment
  primrec

theorem header_primrec : Primrec (fun p : List VObject × VConstVal × Certificate =>
    header p.1 p.2.1 p.2.2) := by
  unfold header
  exact TraceCertificates.checkCode_primrec.comp (Primrec.fst.pair
    ((headerJudgment_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

theorem body_primrec : Primrec (fun p : List VObject × VDefVal × Certificate =>
    body p.1 p.2.1 p.2.2) := by
  unfold body
  exact TraceCertificates.checkCode_primrec.comp (Primrec.fst.pair
    ((bodyJudgment_primrec.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

theorem allowedAxiom_primrec : PrimrecPred DeclarationPolicy.AllowedAxiom :=
  (Primrec.eq.comp Primrec.id (Primrec.const DeclarationPolicy.propExtAxiom)).or
    ((Primrec.eq.comp Primrec.id (Primrec.const DeclarationPolicy.choiceAxiom)).or
      (Primrec.eq.comp Primrec.id (Primrec.const DeclarationPolicy.quotSoundAxiom)))

@[local primrec] theorem header_check {f : α → List VObject} {g : α → VConstVal}
    {h : α → Certificate} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => header (f a) (g a) (h a)) := header_primrec.comp (hf.pair (hg.pair hh))
@[local primrec] theorem body_check {f : α → List VObject} {g : α → VDefVal}
    {h : α → Certificate} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => body (f a) (g a) (h a)) := body_primrec.comp (hf.pair (hg.pair hh))

theorem check_primrec : Primrec (fun p : (List VObject × Certificate) × VDecl =>
    check p.1.1 p.2 p.1.2) := by
  change Primrec₂ (fun (p : List VObject × Certificate) (d : VDecl) => check p.1 d p.2)
  apply DeclarationCoding.apply_primrec
  all_goals dsimp only [AdmissionCertificates.check]
  · apply Primrec.and.comp
    · exact allowedAxiom_primrec.decide.comp Primrec.snd
    · primrec
  · exact Primrec.and.comp (by primrec) (by primrec)
  · exact Primrec.and.comp (by primrec) (by primrec)
  · exact Primrec.and.comp (by primrec) (by primrec)
  · apply PrimrecPred.decide
    primrec
  · apply Primrec.ite
    · primrec
    · exact Primrec.option_isSome.comp (InductiveAdmissionChecker.recognize_primrec.comp Primrec.snd)
    · have ha : Primrec (fun p : (List VObject × Certificate) × VInductDecl =>
          ((p.1.1, p.1.2.2.1), VDecl.induct p.2)) := by
        apply Primrec.pair
        · exact (Primrec.fst.comp Primrec.fst).pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        · change Primrec (fun p : (List VObject × Certificate) × VInductDecl => declarationEquivalence.symm
            (.inr (.inr (.inr (.inr (.inr (.inl p.2)))))))
          exact Primrec.of_equiv_symm.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
            (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
              (Primrec.sumInl.comp Primrec.snd))))))
      have hh := certifiedUpdate_primrec.comp ha
      exact Primrec.option_isSome.comp hh
  · exact Primrec.const false

end Rules

end VibeMath.Research.AdmissionComputability
