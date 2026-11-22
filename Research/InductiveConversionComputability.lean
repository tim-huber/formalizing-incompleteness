import Research.InductiveConversionCertificates
import Research.InductiveSourceComputability

/-! Primitive-recursive checking of complete inductive source conversions. -/

open Lean4Lean

namespace VibeMath.Research.InductiveConversionCertificates

theorem header_primrec : Primrec (fun p : List VObject × VConstVal × VConstVal × HeaderCertificate =>
    header p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hm : Primrec (fun p : List VObject × VConstVal × VConstVal × HeaderCertificate =>
      decide (p.2.2.1.name = p.2.1.name ∧ p.2.2.1.uvars = p.2.1.uvars)) := by
    apply PrimrecPred.decide
    apply PrimrecPred.and <;> apply Primrec.eq.comp <;> primrec
  have ha : Primrec (fun p : List VObject × VConstVal × VConstVal × HeaderCertificate =>
      (p.1, (⟨p.2.1.uvars, [], p.2.1.type, p.2.2.1.type, .sort p.2.2.2.1⟩ : CoreSteps.Judgment),
        p.2.2.2.2)) := by primrec
  exact Primrec.and.comp hm (TraceCertificates.checkCode_primrec.comp ha)

theorem family_primrec : Primrec (fun p : List VObject × VInductiveType × VInductiveType × FamilyCertificate =>
    family p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have ha : Primrec (fun p : List VObject × VInductiveType × VInductiveType × FamilyCertificate =>
      (p.1, p.2.1.toVConstVal, p.2.2.1.toVConstVal, p.2.2.2.1)) := by primrec
  have hb : Primrec (fun p : List VObject × VInductiveType × VInductiveType × FamilyCertificate =>
      (p.1, p.2.1.ctors, p.2.2.1.ctors, p.2.2.2.2)) := by primrec
  have hh := (PairedCertificates.check_primrec header header_primrec).comp hb
  exact Primrec.and.comp (header_primrec.comp ha) hh

theorem check_primrec : Primrec (fun p : List VObject × VInductDecl × VInductDecl × Certificate =>
    check p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hm : Primrec (fun p : List VObject × VInductDecl × VInductDecl × Certificate =>
      decide (p.2.2.1.uvars = p.2.1.uvars ∧ p.2.2.1.nparams = p.2.1.nparams)) := by
    apply PrimrecPred.decide
    apply PrimrecPred.and <;> apply Primrec.eq.comp <;> primrec
  have ha : Primrec (fun p : List VObject × VInductDecl × VInductDecl × Certificate =>
      (p.1, p.2.1.types, p.2.2.1.types, p.2.2.2)) := by primrec
  have hh := (PairedCertificates.check_primrec family family_primrec).comp ha
  exact Primrec.and.comp hm hh

end VibeMath.Research.InductiveConversionCertificates
