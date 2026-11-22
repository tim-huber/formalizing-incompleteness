import Research.InductiveFieldCertificates
import Research.TelescopeParsingComputability

/-! Effective field-sort certification and source-derived elimination metadata. -/

open Lean4Lean

namespace VibeMath.Research.InductiveFieldCertificates

open CoreSteps

/-- The finite environment, universe count, exact dependent context, and remaining certificates. -/
abbrev State := List VObject × Nat × List VExpr × List Certificate

private def enter (s : State) (A : VExpr) : State :=
  (s.1, s.2.1, A :: s.2.2.1, s.2.2.2.tail)

private def finish (s : State) : Bool := decide (s.2.2.2 = [])

private def join (s : State) (A : VExpr) (result : Bool) : Bool :=
  match s.2.2.2.head? with
  | none => false
  | some c => TraceCertificates.checkCode s.1 ⟨s.2.1, s.2.2.1, A, A, .sort c.1⟩ c.2 && result

private theorem join_primrec : Primrec (fun p : State × VExpr × Bool => join p.1 p.2.1 p.2.2) := by
  have hj : Primrec (fun p : (State × VExpr × Bool) × Certificate =>
      (p.1.1.1, (⟨p.1.1.2.1, p.1.1.2.2.1, p.1.2.1, p.1.2.1, .sort p.2.1⟩ : Judgment), p.2.2)) := by
    primrec
  have h := Primrec.option_casesOn
    (Primrec.list_head?.comp
      (show Primrec (fun p : State × VExpr × Bool => p.1.2.2.2) from by primrec))
    (Primrec.const false)
    (Primrec.and.comp (TraceCertificates.checkCode_primrec.comp hj)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  apply h.of_eq
  intro p
  unfold join
  cases p.1.2.2.2.head? <;> rfl

/-- Checking every field trace in the correct context is primitive recursive. -/
theorem checkFields_primrec : Primrec (fun p : State × List VExpr =>
    checkFields p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2) := by
  have he : Primrec₂ enter := by
    unfold enter
    exact (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.list_cons.comp Primrec.snd (by primrec)).pair
          (Primrec.list_tail.comp (by primrec))))
  have hb : Primrec finish := by
    unfold finish
    exact (Primrec.eq.comp (by primrec) (Primrec.const [])).decide
  have h := ListStateRecursion.run_primrec enter finish join he hb join_primrec
  apply (h.comp Primrec.snd Primrec.fst).of_eq
  rintro ⟨⟨objects, U, Γ, cs⟩, ds⟩
  induction ds generalizing Γ cs with
  | nil => rfl
  | cons A ds ih =>
    cases cs <;> simp only [ListStateRecursion.run, enter, join, List.head?_nil,
      List.head?_cons, List.tail_cons, checkFields, ih]

/-- Metadata extraction uses only finite syntax and finitely checked numerical traces. -/
theorem metadata_primrec : Primrec (fun p : State × VExpr =>
    metadata p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2) := by
  have hp := TelescopeParsing.telescope_primrec.comp (Primrec.snd (α := State) (β := VExpr))
  have hs := DependentComputability.spine_primrec.comp (Primrec.snd.comp hp)
  unfold metadata
  dsimp only
  apply Primrec.option_bind hs
  have hc : Primrec (fun p : (State × VExpr) × RecursiveFieldParser.Spine =>
      (p.1.1, (TelescopeParsing.telescope p.1.2).1)) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (hp.comp Primrec.fst))
  apply Primrec.ite (Primrec.eq.comp (checkFields_primrec.comp hc) (Primrec.const true))
  · apply Primrec.option_some.comp
    exact (Primrec.list_map
      (show Primrec (fun p : (State × VExpr) × RecursiveFieldParser.Spine => p.1.1.2.2.2) from by primrec)
      (Primrec.fst.comp₂ Primrec₂.right)).pair
      (DependentCoding.spine_arguments Primrec.snd)
  · exact Primrec.const none

theorem bounds_primrec : Primrec₂ bounds := by
  have h : PrimrecRel (fun (u : VLevel) (s : VLevel × InductiveElimination.Shape) =>
      InductiveUniverses.fieldAllowed u s.1 = true) :=
    Primrec.eq.comp
      (InductiveUniverses.fieldAllowed_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const true)
  have ha := h.forall_mem_list.comp (Primrec.fst.comp Primrec.snd) Primrec.id
  apply Primrec.of_eq ha.decide
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [bounds]

end VibeMath.Research.InductiveFieldCertificates
