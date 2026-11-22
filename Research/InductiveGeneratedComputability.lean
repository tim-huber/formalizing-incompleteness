import Research.InductiveGeneratedCertificates
import Research.InductiveRecursorComputability
import Research.MutualIndexComputability

/-! Effective checking of the actual header- and equation-stage constructor plans. -/

open Lean4Lean

namespace VibeMath.Research.InductiveGeneratedCertificates

open MutualHeaders MutualEquations MutualHeaderCoding MutualHeaderComputability
open MutualEquationComputability InductiveRecursorInputs InductiveSourceParser

/-- Finite environment, universe count, and shared parameter context. -/
abbrev Common := List VObject × Nat × List VExpr
/-- Header-stage finite interface plus one source constructor and trace code. -/
abbrev HeaderInput := Common × (List Indexed × VLevel) × MutualHeaders.Constructor × Nat
/-- Equation-stage interface plus one source constructor and trace code. -/
abbrev EquationInput := Common × (List Entry × VLevel × List VExpr) × MutualHeaders.Constructor × Nat

theorem headerConstructor_primrec : Primrec (fun p : HeaderInput =>
    headerConstructor p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  unfold headerConstructor
  apply Primrec.option_getD.comp _ (Primrec.const false)
  apply Primrec.option_bind (Primrec.list_getElem?.comp (by primrec) (constructor_familyIndex (by primrec)))
  have hp : Primrec (fun p : HeaderInput × Indexed => (p.1.2.1.1, p.1.2.2.1, p.2)) := by primrec
  apply Primrec.option_map (planFor_primrec.comp hp)
  have ha : Primrec (fun p : (HeaderInput × Indexed) × DependentMinors.Plan =>
      (p.1.1.1.1, p.1.1.1.2.1, p.1.1.1.2.2, p.1.1.2.1.1, p.1.1.2.1.2,
        p.2, p.1.2, p.1.1.2.2.2)) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
            ((Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
              (Primrec.snd.pair ((Primrec.snd.comp Primrec.fst).pair
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))))))
  exact (MutualIndexCertificates.headerCheck_primrec.comp ha).to₂

theorem equationConstructor_primrec : Primrec (fun p : EquationInput =>
    equationConstructor p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2) := by
  unfold equationConstructor
  dsimp only
  apply Primrec.option_getD.comp _ (Primrec.const false)
  apply Primrec.option_bind (Primrec.list_getElem?.comp (families_rule (by primrec))
    (constructor_familyIndex (by primrec)))
  apply Primrec.option_map (parsed_rule (by primrec) (by primrec) (by primrec) (by primrec) Primrec.snd)
  have ha : Primrec (fun p : (EquationInput × Indexed) × DependentMinors.Plan =>
      (p.1.1.1, p.1.1.2.1, p.2, p.1.2, p.1.1.2.2.2)) := by primrec
  exact (MutualIndexCertificates.equationCheck_primrec.comp ha).to₂

private theorem names_nodup_primrec : PrimrecPred (fun ns : List Lean.Name => ns.Nodup) := by
  have hm : PrimrecRel (fun (ns : List Lean.Name) (n : Lean.Name) => n ∈ ns) :=
    (Primrec.eq (α := Lean.Name)).exists_mem_list.of_eq (by simp)
  have hmem : PrimrecRel (fun (n : Lean.Name) (ns : List Lean.Name) => n ∈ ns) :=
    hm.comp Primrec.snd Primrec.fst
  have hj : Primrec (fun p : Unit × Lean.Name × List Lean.Name × Bool =>
      decide (p.2.1 ∉ p.2.2.1) && p.2.2.2) :=
    Primrec.and.comp (hmem.not.decide.comp (by primrec) (by primrec)) (by primrec)
  have h := ListStateRecursion.runWithTail_primrec
    (fun (_ : Unit) (_ : Lean.Name) => ()) (fun _ => true)
    (fun _ n rest result => decide (n ∉ rest) && result) (Primrec.const ()) (Primrec.const true) hj
  have hd : Primrec (fun ns : List Lean.Name => decide ns.Nodup) := by
    apply (h.comp Primrec.id (Primrec.const ())).of_eq
    intro ns
    dsimp only [id]
    induction ns with
    | nil => rfl
    | cons n ns ih => rw [ListStateRecursion.runWithTail, ih]; simp
  exact PrimrecPred.of_eq (Primrec.eq.comp hd (Primrec.const true)) (by simp)

private theorem all_rule {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {p : α → β → Bool} (hx : Primrec xs) (hp : Primrec₂ p) :
    Primrec (fun a => (xs a).all (p a)) := by
  have h : PrimrecRel (fun b a => p a b = true) :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have ha := h.forall_mem_list.comp hx Primrec.id
  apply Primrec.of_eq ha.decide
  intro a
  apply Bool.eq_iff_iff.mpr
  simp

/-- Finite source block, elimination flag, and one trace code. -/
abbrev HeaderBlockInput := List VObject × (Settings × Block) × Nat

theorem headerChecks_primrec : Primrec (fun p : HeaderBlockInput =>
    headerChecks p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2) := by
  have hn : PrimrecPred (fun p : HeaderBlockInput =>
      ((families (entries p.2.1.1.1 p.2.1.1.2 p.2.1.2)).map Indexed.name).Nodup) :=
    names_nodup_primrec.comp (Primrec.list_map
      (families_rule (entries_primrec.comp (Primrec.fst.comp Primrec.snd))) (indexed_name Primrec.snd).to₂)
  have hc : Primrec (fun p : HeaderBlockInput × MutualHeaders.Constructor =>
      ((p.1.1, universes p.1.2.1.1.1 p.1.2.1.1.2,
          DependentTelescope.context [] (parameters p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2)),
        (families (entries p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2), elimination p.1.2.1.1.2), p.2, p.1.2.2)) := by
    apply Primrec.pair
    · exact (Primrec.fst.comp Primrec.fst).pair
        ((universes_primrec.comp (by primrec) (by primrec)).pair
          (MutualIndexCertificates.context_rule (Primrec.const [])
            (parameters_primrec.comp (by primrec))))
    · exact ((families_rule (entries_primrec.comp (by primrec))).pair
        (elimination_primrec.comp (by primrec))).pair (Primrec.snd.pair (by primrec))
  exact Primrec.and.comp hn.decide
    (all_rule (constructors_primrec.comp (Primrec.fst.comp Primrec.snd))
      (headerConstructor_primrec.comp hc).to₂)

/-- Finite source block and the computed minor types, with the equation trace code. -/
abbrev EquationBlockInput := List VObject × (Settings × Block) × List VExpr × Nat

theorem equationChecks_primrec : Primrec (fun p : EquationBlockInput =>
    equationChecks p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2.1 p.2.2.2) := by
  have hc : Primrec (fun p : EquationBlockInput × MutualHeaders.Constructor =>
      ((p.1.1, universes p.1.2.1.1.1 p.1.2.1.1.2,
          DependentTelescope.context [] (parameters p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2)),
        (entries p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2, elimination p.1.2.1.1.2, p.1.2.2.1), p.2, p.1.2.2.2)) := by
    apply Primrec.pair
    · exact (Primrec.fst.comp Primrec.fst).pair
        ((universes_primrec.comp (by primrec) (by primrec)).pair
          (MutualIndexCertificates.context_rule (Primrec.const [])
            (parameters_primrec.comp (by primrec))))
    · exact (entries_primrec.comp (by primrec)).pair
        ((elimination_primrec.comp (by primrec)).pair (by primrec)) |>.pair (Primrec.snd.pair (by primrec))
  exact all_rule (constructors_primrec.comp (Primrec.fst.comp Primrec.snd))
    (equationConstructor_primrec.comp hc).to₂

end VibeMath.Research.InductiveGeneratedCertificates
