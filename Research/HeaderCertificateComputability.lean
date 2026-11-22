import Research.HeaderCertificates
import Research.GeneratedPackageComputability
import Research.ListStateRecursion

/-! Primitive-recursive source-header certificate checking and insertion. -/

open Lean4Lean

namespace VibeMath.Research.HeaderCertificates

theorem one_primrec : Primrec (fun p : List VObject × VConstant × Certificate => one p.1 p.2.1 p.2.2) := by
  have ha : Primrec (fun p : List VObject × VConstant × Certificate =>
      (p.1, (⟨p.2.1.uvars, [], p.2.1.type, p.2.1.type, .sort p.2.2.1⟩ : CoreSteps.Judgment), p.2.2.2)) := by primrec
  exact TraceCertificates.checkCode_primrec.comp ha

private def enter (s : List VObject × List Certificate) (_ : Lean.Name × VConstant) := (s.1, s.2.tail)
private def finish (s : List VObject × List Certificate) : Bool := decide (s.2 = [])
private def join (s : List VObject × List Certificate) (h : Lean.Name × VConstant) (rest : Bool) : Bool :=
  match s.2.head? with
  | none => false
  | some c => one s.1 h.2 c && rest

theorem check_primrec : Primrec (fun p : List VObject × List (Lean.Name × VConstant) × List Certificate =>
    check p.1 p.2.1 p.2.2) := by
  have he : Primrec₂ enter :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec finish := (Primrec.eq.comp Primrec.snd (Primrec.const [])).decide
  have hj : Primrec (fun p : (List VObject × List Certificate) × (Lean.Name × VConstant) × Bool =>
      join p.1 p.2.1 p.2.2) := by
    have ha : Primrec (fun p : ((List VObject × List Certificate) × (Lean.Name × VConstant) × Bool) × Certificate =>
        (p.1.1.1, p.1.2.1.2, p.2)) := by primrec
    have h := Primrec.option_casesOn (Primrec.list_head?.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const false) (Primrec.and.comp (one_primrec.comp ha)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
    apply h.of_eq
    intro p
    unfold join
    cases p.1.2.head? <;> rfl
  have h := ListStateRecursion.run_primrec enter finish join he hb hj
  apply (h.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))).of_eq
  rintro ⟨objects, hs, cs⟩
  induction hs generalizing cs with
  | nil => rfl
  | cons entry hs ih =>
    cases cs <;> simp only [ListStateRecursion.run, enter, join, List.head?_nil, List.head?_cons,
      List.tail_cons, check, ih]

theorem add_primrec : Primrec (fun p : List VObject × List (Lean.Name × VConstant) × List Certificate =>
    add p.1 p.2.1 p.2.2) :=
  Primrec.ite (Primrec.eq.comp check_primrec (Primrec.const true))
    (GeneratedPackage.addHeadersFinite_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const none)

end VibeMath.Research.HeaderCertificates
