import Research.ConvertedInductiveCertificates
import Research.InductiveConversionComputability

/-! Effective preparation and assembly through a checked whole-source conversion. -/

open Lean4Lean

namespace VibeMath.Research

namespace ConvertedInductivePreparation

open InductiveSourceParser

/-- Starting environment, actual and displayed sources, and preparation proof data. -/
abbrev Input := List VObject × VInductDecl × VInductDecl × Certificate

theorem prepare_primrec : Primrec (fun p : Input => prepare p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold prepare
  apply Primrec.option_bind (parse_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hf : Primrec (fun p : Input × Block =>
      (p.1.1, InductiveSourceHeaders.families p.1.2.1, p.1.2.2.2.1.1.1)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((InductiveSourceHeaders.families_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))
  apply Primrec.option_bind (HeaderCertificates.add_primrec.comp hf)
  have hbase : Primrec (fun p : (Input × Block) × List VObject => p.1.1) := Primrec.fst.comp Primrec.fst
  have hd := Primrec.snd.comp (Primrec.snd.comp hbase)
  have hv : Primrec (fun p : (Input × Block) × List VObject =>
      (p.2, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.2)) :=
    Primrec.snd.pair ((Primrec.fst.comp (Primrec.snd.comp hbase)).pair
      ((Primrec.fst.comp hd).pair (Primrec.snd.comp (Primrec.snd.comp hd))))
  have hvcheck := InductiveConversionCertificates.check_primrec.comp hv
  apply Primrec.ite (Primrec.eq.comp hvcheck (Primrec.const true))
  · have hm : Primrec (fun p : (Input × Block) × List VObject =>
        (p.2, p.1.1.2.2.1.uvars, p.1.2, p.1.1.2.2.2.1.2)) :=
      Primrec.snd.pair ((declarationUniverses (Primrec.fst.comp hd)).pair
        ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hd)))))
    apply Primrec.option_bind (InductivePermissions.validate_primrec.comp hm)
    have hbase' : Primrec (fun p : ((Input × Block) × List VObject) × InductivePermissions.Metadata =>
        p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hc : Primrec (fun p : ((Input × Block) × List VObject) × InductivePermissions.Metadata =>
        (p.1.2, InductiveSourceHeaders.constructors p.1.1.1.2.1, p.1.1.1.2.2.2.1.1.2)) :=
      (Primrec.snd.comp Primrec.fst).pair
        ((InductiveSourceHeaders.constructors_primrec.comp (Primrec.fst.comp (Primrec.snd.comp hbase'))).pair
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbase')))))))
    apply Primrec.option_bind (HeaderCertificates.add_primrec.comp hc)
    exact Primrec.option_some.comp
      ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  · exact Primrec.const none

end ConvertedInductivePreparation

namespace ConvertedInductiveAdmission

/-- Starting environment, original source, and complete assembly proof data. -/
abbrev Input := List VObject × VInductDecl × Certificate

theorem assemble_primrec : Primrec (fun p : Input => assemble p.1 p.2.1 p.2.2) := by
  unfold assemble
  have hp : Primrec (fun p : Input => (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) := by primrec
  have hpcheck := ConvertedInductivePreparation.prepare_primrec.comp hp
  apply Primrec.option_bind hpcheck
  have hf : Primrec (fun p : Input × ConvertedInductivePreparation.Prepared =>
      (p.2.2.2, ((p.1.2.2.1.uvars, p.2.2.1.2.1), p.2.1), p.1.2.2.2.2)) := by
    apply Primrec.pair (by primrec)
    exact (((InductiveSourceParser.declarationUniverses (by primrec)).pair (by primrec)).pair (by primrec)).pair (by primrec)
  have hfcheck := InductiveAssembly.finish_primrec.comp hf
  apply Primrec.option_bind hfcheck
  exact Primrec.option_some.comp (by primrec)

end ConvertedInductiveAdmission

end VibeMath.Research
