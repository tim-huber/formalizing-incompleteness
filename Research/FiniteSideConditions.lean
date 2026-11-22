import Research.ComputabilityRules

/-! Effective finite environment lookup and core-rule side conditions. -/

open Lean4Lean

namespace VibeMath.Research.FiniteSideConditions

open CoreSteps FiniteCertificates

theorem lookup_formula (ctx : List VExpr) (i : Nat) :
    lookup ctx i = ctx[i]?.map (fun e => e.liftN (i + 1)) := by
  induction ctx generalizing i with
  | nil => rfl
  | cons a ctx ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp [lookup, ih, Option.map_map, Function.comp_def, VExpr.liftN_liftN]

theorem lookup_primrec : Primrec₂ lookup := by
  have h : Primrec (fun p : List VExpr × Nat => p.1[p.2]?.map (fun e => e.liftN (p.2 + 1))) := by
    apply Primrec.option_map Primrec.list_getElem?
    exact ExprCoding.liftN_primrec.comp₂
      (Primrec₂.pair.comp₂ (Primrec.succ.comp₂ (Primrec.snd.comp₂ Primrec₂.left)) (Primrec₂.const 0))
      Primrec₂.right
  exact h.of_eq fun p => (lookup_formula p.1 p.2).symm

private def lookupStep (p : Lean.Name × Option VConstant) (o : VObject) : Option VConstant :=
  match o with
  | .const name ci => if name = p.1 then some ci else p.2
  | .defeq _ => p.2

private theorem lookupStep_primrec : Primrec₂ lookupStep := by
  exact RecordCoding.object_cases_primrec
    (fun (p : Lean.Name × Option VConstant) (d : Lean.Name × VConstant) =>
      if d.1 = p.1 then some d.2 else p.2)
    (fun p _ => p.2) (by primrec) (by primrec)

theorem lookupConstant_primrec : Primrec₂ lookupConstant := by
  have h : Primrec (fun p : List VObject × Lean.Name =>
      p.1.foldr (fun o acc => lookupStep (p.2, acc) o) none) := by
    apply Primrec.list_foldr (h := fun p s => lookupStep (p.2, s.2) s.1)
      Primrec.fst (Primrec.const none)
    exact lookupStep_primrec.comp₂
      (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) (Primrec.snd.comp₂ Primrec₂.right))
      (Primrec.fst.comp₂ Primrec₂.right)
  apply h.of_eq
  rintro ⟨objects, query⟩
  dsimp only
  induction objects with
  | nil => rfl
  | cons o os ih =>
    rw [List.foldr_cons, ih]
    cases o <;> rfl

theorem object_mem_primrec : PrimrecRel (fun (o : VObject) (os : List VObject) => o ∈ os) := by
  have h := (Primrec.eq (α := VObject)).exists_mem_list
  exact h.swap.of_eq fun o os => by simp

theorem levels_wf_primrec : PrimrecRel (fun (n : Nat) (ls : List VLevel) => ∀ u ∈ ls, u.WF n) :=
  LevelCoding.wf_primrec.swap.forall_mem_list.swap

theorem forall₂_iff_getD (xs ys : List VLevel) :
    List.Forall₂ (· ≈ ·) xs ys ↔ xs.length = ys.length ∧
      ∀ i < xs.length, xs.getD i .zero ≈ ys.getD i .zero := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_⟩
    have hj : i < ys.length := by omega
    simpa [List.getD_eq_getElem?_getD, hi, hj] using h i hi hj
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi hj => ?_⟩
    simpa [List.getD_eq_getElem?_getD, hi, hj] using h i hi

theorem levels_equiv_primrec : PrimrecRel (List.Forall₂ (fun u v : VLevel => u ≈ v)) := by
  have hr : PrimrecRel (fun (p : List VLevel × List VLevel) i =>
      p.1.getD i .zero ≈ p.2.getD i .zero) :=
    LevelSmallModel.equiv_primrec.comp
      ((Primrec.list_getD VLevel.zero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD VLevel.zero).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hh := PrimrecPred.forall_lt' (Primrec.list_length.comp Primrec.fst) hr
  have he : PrimrecPred (fun p : List VLevel × List VLevel => p.1.length = p.2.length) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  exact (he.and hh).of_eq fun p => (forall₂_iff_getD p.1 p.2).symm

end VibeMath.Research.FiniteSideConditions
