import Research.MutualRecursorHeaders
import Research.MutualEquationComputability

/-! Effective construction of closed recursor headers and canonical application checks. -/

open Lean4Lean

namespace VibeMath.Research.MutualEquations

open MutualHeaders DependentTelescope DependentComputability MutualHeaderCoding
open MutualHeaderComputability MutualEquationComputability

theorem recursorHeaders_primrec : Primrec
    (fun p : List Entry × VLevel × List VExpr × List VExpr × Nat =>
      recursorHeaders p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hrow : Primrec (fun p : (List Entry × VLevel × List VExpr × List VExpr × Nat) × Entry =>
      (p.2.2.1, (⟨p.1.2.2.2.2, foralls p.1.2.2.2.1
        (header (families p.1.1) p.1.2.1 p.2.1 p.1.2.2.1)⟩ : VConstant))) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (PolynomialCoding.constant_mk (by primrec)
        (foralls_rule (by primrec) (header_rule (families_rule (by primrec)) (by primrec)
          (Primrec.fst.comp Primrec.snd) (by primrec))))
  exact Primrec.list_map Primrec.fst hrow.to₂

theorem canonicalCheck_primrec : Primrec
    (fun p : List Entry × List VExpr × Nat => canonicalCheck p.1 p.2.1 p.2.2) := by
  have hp : Primrec VLevel.params :=
    Primrec.list_map Primrec.list_range (LevelCoding.param_primrec.comp₂ Primrec₂.right)
  have he : PrimrecRel (fun (entry : Entry) (s : List VExpr × Nat) =>
      entry.1.parameters = freshVariables s.1.length ∧ entry.2.2 = VLevel.params s.2) :=
    (Primrec.eq.comp (indexed_parameters (Primrec.fst.comp Primrec.fst))
      (freshVariables_primrec.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))).and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (hp.comp (Primrec.snd.comp Primrec.snd)))
  have hc : PrimrecPred (fun p : List Entry × List VExpr × Nat =>
      canonicalCheck p.1 p.2.1 p.2.2 = true) :=
    PrimrecPred.of_eq he.forall_mem_list (fun p => (canonicalCheck_iff p.1 p.2.1 p.2.2).symm)
  simpa using hc.decide

end VibeMath.Research.MutualEquations
