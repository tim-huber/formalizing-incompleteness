import Research.ExprFold
import Research.LevelEquivalenceComputability

/-! Primitive-recursiveness of the expression operations used in core rules. -/

open Lean4Lean

namespace VibeMath.Research.ExprCoding

theorem rebuild_primrec {α : Type*} [Primcodable α]
    (enter : α → α) (bv : α → Nat → VExpr) (so : α → VLevel → VExpr)
    (co : α → Lean.Name × List VLevel → VExpr)
    (he : Primrec enter) (hb : Primrec₂ bv) (hs : Primrec₂ so) (hc : Primrec₂ co) :
    Primrec₂ (fold enter bv so co (fun _ p => .app p.1 p.2)
      (fun _ p => .lam p.1 p.2) (fun _ p => .forallE p.1 p.2)) :=
  fold_primrec default enter bv so co _ _ _ he hb hs hc
    (app_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
    (lam_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
    (forallE_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))

theorem liftN_primrec : Primrec₂ (fun (p : Nat × Nat) e => VExpr.liftN p.1 e p.2) := by
  have hb : Primrec₂ (fun (p : Nat × Nat) i => VExpr.bvar (liftVar p.1 i p.2)) := by
    apply bvar_primrec.comp₂
    unfold liftVar
    apply Primrec.ite (by primrec) Primrec.snd
    primrec
  have h := rebuild_primrec (fun p : Nat × Nat => (p.1, p.2 + 1))
    (fun p i => VExpr.bvar (liftVar p.1 i p.2)) (fun _ u => VExpr.sort u)
    (fun _ p => VExpr.const p.1 p.2) (by primrec) hb
    (sort_primrec.comp₂ Primrec₂.right)
    (const_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
  apply h.of_eq
  intro p e
  induction e generalizing p <;> simp only [fold, VExpr.liftN, *]

theorem lift_primrec : Primrec VExpr.lift := liftN_primrec.comp (Primrec.const (1, 0)) Primrec.id

theorem instL_primrec : Primrec₂ VExpr.instL := by
  have hc : Primrec₂ (fun (ls : List VLevel) (p : Lean.Name × List VLevel) =>
      VExpr.const p.1 (p.2.map (VLevel.inst ls))) := by
    apply const_primrec.comp (Primrec.fst.comp Primrec.snd)
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    exact LevelCoding.inst_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right
  have h := rebuild_primrec (id : List VLevel → List VLevel)
    (fun _ i => VExpr.bvar i) (fun ls u => VExpr.sort (u.inst ls))
    (fun ls p => VExpr.const p.1 (p.2.map (VLevel.inst ls))) Primrec.id
    (bvar_primrec.comp₂ Primrec₂.right) (sort_primrec.comp₂ LevelCoding.inst_primrec) hc
  apply h.of_eq
  intro ls e
  induction e <;> simp only [fold, VExpr.instL, id_eq, *]

theorem instVar_primrec : Primrec₂ (fun (p : VExpr × Nat) i => VExpr.instVar i p.1 p.2) := by
  unfold VExpr.instVar
  apply Primrec.ite (by primrec) (bvar_primrec.comp Primrec.snd)
  apply Primrec.ite (by primrec)
  · exact liftN_primrec.comp
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.const 0)) (Primrec.fst.comp Primrec.fst)
  · exact bvar_primrec.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

theorem inst_primrec : Primrec₂ (fun (p : VExpr × Nat) e => VExpr.inst e p.1 p.2) := by
  have h := rebuild_primrec (fun p : VExpr × Nat => (p.1, p.2 + 1))
    (fun p i => VExpr.instVar i p.1 p.2) (fun _ u => VExpr.sort u)
    (fun _ p => VExpr.const p.1 p.2) (by primrec) instVar_primrec
    (sort_primrec.comp₂ Primrec₂.right)
    (const_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
  apply h.of_eq
  intro p e
  induction e generalizing p <;> simp only [fold, VExpr.inst, *]

theorem instantiate_primrec : Primrec₂ (fun e a : VExpr => e.inst a) :=
  inst_primrec.comp (Primrec.snd.pair (Primrec.const 0)) Primrec.fst

end VibeMath.Research.ExprCoding
