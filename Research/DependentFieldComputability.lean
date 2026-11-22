import Research.RecursiveParserComputability

/-! Effective family selection and context-sensitive scanning of every constructor field. -/

open Lean4Lean

namespace VibeMath.Research.DependentComputability

open DependentCoding RecursiveFieldParser RecursiveFieldSelection DependentConstructorPlans

theorem select_primrec : Primrec₂ select := by
  have hj : Primrec (fun p : View × Family × Option Selected =>
      if matchesFamily p.2.1 p.1 then some (Selected.mk p.2.1 (argument p.2.1 p.1)) else p.2.2) :=
    Primrec.ite (Primrec.eq.comp (matchesFamily_rule (by primrec) (by primrec)) (Primrec.const true))
      (Primrec.option_some.comp (selected_mk (by primrec) (argument_rule (by primrec) (by primrec))))
      (by primrec)
  have h := ListStateRecursion.run_primrec (fun (v : View) (_ : Family) => v)
    (fun _ => (none : Option Selected))
    (fun v f r => if matchesFamily f v then some (Selected.mk f (argument f v)) else r)
    (by primrec) (Primrec.const none) hj
  apply h.of_eq
  intro fs v
  induction fs <;> simp only [ListStateRecursion.run, select, *]

/-- Positivity, exact interface selection, and complete field extraction form one effective classifier. -/
theorem classify_primrec : Primrec₂ (fun (s : List Lean.Name × List Family) e =>
    classify s.1 s.2 e) := by
  unfold classify
  apply Primrec.ite
    (Primrec.eq.comp (StrictPositivity.free_primrec.comp (by primrec) Primrec.snd) (Primrec.const true))
    (Primrec.const (some none))
  apply Primrec.ite
    (Primrec.eq.comp (StrictPositivity.check_primrec.comp (by primrec) Primrec.snd) (Primrec.const true))
  · apply Primrec.option_bind (view_primrec.comp Primrec.snd)
    apply Primrec.option_map (select_primrec.comp (by primrec) Primrec.snd)
    exact (Primrec.option_some.comp Primrec.snd).to₂
  · exact Primrec.const none

theorem underField_primrec : Primrec underField :=
  family_mk (family_name Primrec.id) (family_levels Primrec.id)
    (Primrec.list_map (family_parameters Primrec.id) (ComputabilityRules.lift Primrec.snd).to₂)
    (family_numIndices Primrec.id)

/-- Family interfaces are weakened after every dependent field, with no fixed telescope length. -/
theorem fields_primrec : Primrec₂ (fun (s : List Lean.Name × List Family) domains =>
    fields s.1 s.2 domains) := by
  have he : Primrec₂ (fun (s : List Lean.Name × List Family) (_ : VExpr) =>
      (s.1, s.2.map underField)) :=
    (Primrec.fst.comp Primrec.fst).pair
      (Primrec.list_map (Primrec.snd.comp Primrec.fst) (underField_primrec.comp₂ Primrec₂.right))
  have hj : Primrec (fun p : (List Lean.Name × List Family) × VExpr × Option (List (Option Selected)) =>
      do
        let r ← classify p.1.1 p.1.2 p.2.1
        let rs ← p.2.2
        pure (r :: rs)) := by
    apply Primrec.option_bind (classify_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.run_primrec
    (fun (s : List Lean.Name × List Family) (_ : VExpr) => (s.1, s.2.map underField))
    (fun _ => some ([] : List (Option Selected)))
    (fun s A rest => do
      let r ← classify s.1 s.2 A
      let rs ← rest
      pure (r :: rs)) he (Primrec.const _) hj
  apply (h.comp Primrec.snd Primrec.fst).to₂.of_eq
  intro s domains
  induction domains generalizing s <;> simp only [ListStateRecursion.run, fields, *]

end VibeMath.Research.DependentComputability
