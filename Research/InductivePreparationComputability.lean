import Research.InductivePreparation
import Research.InductiveSourceHeaderComputability
import Research.InductivePermissionComputability

/-! Primitive-recursive preparation of a normalized source block. -/

open Lean4Lean

namespace VibeMath.Research.InductivePreparation

open InductiveSourceParser

/-- Complete original declaration data and its source-preparation certificates. -/
abbrev Input := List VObject × VInductDecl × Certificate

theorem prepare_primrec : Primrec (fun p : Input => prepare p.1 p.2.1 p.2.2) := by
  unfold prepare
  apply Primrec.option_bind (parse_primrec.comp (Primrec.fst.comp Primrec.snd))
  have hf : Primrec (fun p : Input × Block =>
      (p.1.1, InductiveSourceHeaders.families p.1.2.1, p.1.2.2.1.1)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((InductiveSourceHeaders.families_primrec.comp (by primrec)).pair (by primrec))
  apply Primrec.option_bind (HeaderCertificates.add_primrec.comp hf)
  have hm : Primrec (fun p : (Input × Block) × List VObject =>
      (p.2, p.1.1.2.1.uvars, p.1.2, p.1.1.2.2.2)) :=
    Primrec.snd.pair ((declarationUniverses (by primrec)).pair
      ((Primrec.snd.comp Primrec.fst).pair (by primrec)))
  apply Primrec.option_bind (InductivePermissions.validate_primrec.comp hm)
  have hbase : Primrec (fun p : ((Input × Block) × List VObject) × InductivePermissions.Metadata =>
      p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec (fun p : ((Input × Block) × List VObject) × InductivePermissions.Metadata =>
      (p.1.2, InductiveSourceHeaders.constructors p.1.1.1.2.1, p.1.1.1.2.2.1.2)) :=
    (Primrec.snd.comp Primrec.fst).pair
      ((InductiveSourceHeaders.constructors_primrec.comp (Primrec.fst.comp (Primrec.snd.comp hbase))).pair
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hbase)))))
  apply Primrec.option_bind (HeaderCertificates.add_primrec.comp hc)
  exact Primrec.option_some.comp
    ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

end VibeMath.Research.InductivePreparation
