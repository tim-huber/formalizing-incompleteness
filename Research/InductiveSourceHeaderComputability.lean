import Research.InductiveSourceHeaders
import Research.HeaderCertificateComputability
import Research.InductiveSourceComputability

/-! Effective extraction and checked insertion of the two original source-header batches. -/

open Lean4Lean

namespace VibeMath.Research.InductiveSourceHeaders

open InductiveSourceParser

theorem families_primrec : Primrec families :=
  Primrec.list_map (declarationTypes Primrec.id)
    ((sourceName (familyConstant Primrec.snd)).pair (sourceConstant (familyConstant Primrec.snd))).to₂

theorem constructors_primrec : Primrec constructors := by
  unfold constructors
  apply Primrec.list_flatMap (declarationTypes Primrec.id)
  exact (Primrec.list_map (familyConstructors Primrec.snd)
    ((sourceName Primrec.snd).pair (sourceConstant Primrec.snd)).to₂).to₂

/-- Both original source phases, with numerical type proofs and freshness checks, are primitive recursive. -/
theorem add_primrec : Primrec (fun p : List VObject × VInductDecl × Certificate => add p.1 p.2.1 p.2.2) := by
  have hf : Primrec (fun p : List VObject × VInductDecl × Certificate =>
      (p.1, families p.2.1, p.2.2.1)) :=
    Primrec.fst.pair ((families_primrec.comp (Primrec.fst.comp Primrec.snd)).pair (by primrec))
  unfold add
  apply Primrec.option_bind (HeaderCertificates.add_primrec.comp hf)
  have hc : Primrec (fun p : (List VObject × VInductDecl × Certificate) × List VObject =>
      (p.2, constructors p.1.2.1, p.1.2.2.2)) :=
    Primrec.snd.pair ((constructors_primrec.comp (by primrec)).pair (by primrec))
  exact HeaderCertificates.add_primrec.comp hc

end VibeMath.Research.InductiveSourceHeaders
