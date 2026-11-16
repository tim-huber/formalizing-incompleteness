import Research.LevelRecursion

/-!
Formal primitive-recursiveness of universe evaluation, parameter substitution,
and scope checking, with respect to our explicit numerical coding.
-/

open Lean4Lean

namespace VibeMath.Research.LevelCoding

theorem imax_nat_primrec : Primrec₂ Lean.Nat.imax := by
  unfold Lean.Nat.imax
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const 0) Primrec.nat_max

theorem eval_primrec : Primrec₂ (fun ls u => VLevel.eval ls u) := by
  have h := fold_primrec (fun _ : List Nat => 0) (fun ls i => ls.getD i 0)
    (fun _ n => n + 1) (fun _ p => max p.1 p.2)
    (fun _ p => Lean.Nat.imax p.1 p.2)
    (Primrec.const 0) (Primrec.list_getD 0)
    (Primrec.succ.comp₂ Primrec₂.right)
    (Primrec.nat_max.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
    (imax_nat_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
  apply h.of_eq
  intro ls u
  induction u <;> simp only [fold, VLevel.eval, *]

theorem inst_primrec : Primrec₂ (fun ls u => VLevel.inst ls u) := by
  have h := fold_primrec (fun _ : List VLevel => VLevel.zero)
    (fun ls i => ls.getD i VLevel.zero) (fun _ u => VLevel.succ u)
    (fun _ p => VLevel.max p.1 p.2) (fun _ p => VLevel.imax p.1 p.2)
    (Primrec.const VLevel.zero) (Primrec.list_getD VLevel.zero)
    (succ_primrec.comp₂ Primrec₂.right)
    (max_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
    (imax_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
  apply h.of_eq
  intro ls u
  induction u <;> simp only [fold, VLevel.inst, *]

theorem bound_primrec : Primrec LevelDecision.bound := by
  have h := fold_primrec (fun _ : Unit => 0) (fun _ i => i + 1)
    (fun _ n => n) (fun _ (p : Nat × Nat) => max p.1 p.2)
    (fun _ (p : Nat × Nat) => max p.1 p.2)
    (Primrec.const 0) (Primrec.succ.comp₂ Primrec₂.right) Primrec₂.right
    (Primrec.nat_max.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
    (Primrec.nat_max.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
  apply (h.comp (Primrec.const ()) Primrec.id).of_eq
  intro u
  dsimp only [id]
  induction u <;> simp only [fold, LevelDecision.bound, *]

theorem wf_iff_bound (n : Nat) (u : VLevel) : u.WF n ↔ LevelDecision.bound u ≤ n := by
  induction u <;> simp [VLevel.WF, LevelDecision.bound, *, Nat.lt_iff_add_one_le]

theorem wf_primrec : PrimrecRel VLevel.WF :=
  (Primrec.nat_le.comp (bound_primrec.comp Primrec.snd) Primrec.fst).of_eq
    fun x => (wf_iff_bound x.1 x.2).symm

end VibeMath.Research.LevelCoding
