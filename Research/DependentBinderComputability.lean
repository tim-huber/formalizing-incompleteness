import Research.DependentWeakening
import Research.ComputabilityRules
import Research.ListStateRecursion

/-! Effective operations on arbitrary dependent telescopes and argument lists. -/

open Lean4Lean

namespace VibeMath.Research.DependentComputability

open DependentTelescope

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem liftN_rule {e : α → VExpr} {n k : α → Nat}
    (he : Primrec e) (hn : Primrec n) (hk : Primrec k) :
    Primrec (fun x => (e x).liftN (n x) (k x)) := ExprCoding.liftN_primrec.comp (hn.pair hk) he

@[primrec] theorem inst_rule {e a : α → VExpr} {k : α → Nat}
    (he : Primrec e) (ha : Primrec a) (hk : Primrec k) :
    Primrec (fun x => (e x).inst (a x) (k x)) := ExprCoding.inst_primrec.comp (ha.pair hk) he

end Rules

theorem foralls_primrec : Primrec₂ foralls := by
  have h := ListStateRecursion.run_primrec
    (fun (s : VExpr) (_ : VExpr) => s) id (fun _ A r => VExpr.forallE A r)
    (by primrec) Primrec.id (by primrec)
  apply h.of_eq
  intro domains result
  induction domains <;> simp only [ListStateRecursion.run, foralls, id_eq, *]

theorem lambdas_primrec : Primrec₂ lambdas := by
  have h := ListStateRecursion.run_primrec
    (fun (s : VExpr) (_ : VExpr) => s) id (fun _ A r => VExpr.lam A r)
    (by primrec) Primrec.id (by primrec)
  apply h.of_eq
  intro domains result
  induction domains <;> simp only [ListStateRecursion.run, lambdas, id_eq, *]

theorem applyFresh_primrec : Primrec₂ applyFresh := by
  have h := ListStateRecursion.run_primrec
    (fun (s : VExpr) (_ : VExpr) => VExpr.app s.lift (.bvar 0)) id (fun _ _ r => r)
    (by primrec) Primrec.id (by primrec)
  apply h.of_eq
  intro domains f
  induction domains generalizing f <;> simp only [ListStateRecursion.run, applyFresh, id_eq, *]

theorem apply_primrec : Primrec₂ DependentArguments.apply := by
  have h := ListStateRecursion.run_primrec VExpr.app id (fun _ _ r => r)
    (by primrec) Primrec.id (by primrec)
  apply (h.comp Primrec.snd Primrec.fst).to₂.of_eq
  intro f args
  induction args generalizing f <;>
    simp only [ListStateRecursion.run, DependentArguments.apply, id_eq, *]

theorem telescopeLift_primrec : Primrec₂ (fun ds (p : Nat × Nat) => lift p.1 p.2 ds) := by
  have h := ListStateRecursion.run_primrec
    (fun (p : Nat × Nat) (_ : VExpr) => (p.1, p.2 + 1)) (fun _ => ([] : List VExpr))
    (fun p A r => A.liftN p.1 p.2 :: r) (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro domains p
  induction domains generalizing p <;> simp only [ListStateRecursion.run, lift, *]

theorem telescopeInst_primrec : Primrec₂ (fun ds (p : VExpr × Nat) => instantiate p.1 p.2 ds) := by
  have h := ListStateRecursion.run_primrec
    (fun (p : VExpr × Nat) (_ : VExpr) => (p.1, p.2 + 1)) (fun _ => ([] : List VExpr))
    (fun p A r => A.inst p.1 p.2 :: r) (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro domains p
  induction domains generalizing p <;> simp only [ListStateRecursion.run, instantiate, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem foralls_rule {ds : α → List VExpr} {e : α → VExpr}
    (hd : Primrec ds) (he : Primrec e) :
    Primrec (fun x => foralls (ds x) (e x)) := foralls_primrec.comp hd he

@[primrec] theorem lambdas_rule {ds : α → List VExpr} {e : α → VExpr}
    (hd : Primrec ds) (he : Primrec e) :
    Primrec (fun x => lambdas (ds x) (e x)) := lambdas_primrec.comp hd he

@[primrec] theorem applyFresh_rule {ds : α → List VExpr} {e : α → VExpr}
    (hd : Primrec ds) (he : Primrec e) :
    Primrec (fun x => applyFresh (ds x) (e x)) := applyFresh_primrec.comp hd he

@[primrec] theorem apply_rule {e : α → VExpr} {args : α → List VExpr}
    (he : Primrec e) (ha : Primrec args) :
    Primrec (fun x => DependentArguments.apply (e x) (args x)) := apply_primrec.comp he ha

@[primrec] theorem telescopeLift_rule {ds : α → List VExpr} {n k : α → Nat}
    (hd : Primrec ds) (hn : Primrec n) (hk : Primrec k) :
    Primrec (fun x => lift (n x) (k x) (ds x)) := telescopeLift_primrec.comp hd (hn.pair hk)

@[primrec] theorem telescopeInst_rule {ds : α → List VExpr} {e : α → VExpr} {k : α → Nat}
    (hd : Primrec ds) (he : Primrec e) (hk : Primrec k) :
    Primrec (fun x => instantiate (e x) (k x) (ds x)) := telescopeInst_primrec.comp hd (he.pair hk)

@[primrec] theorem motiveType_rule {ds : α → List VExpr} {f : α → VExpr} {v : α → VLevel}
    (hd : Primrec ds) (hf : Primrec f) (hv : Primrec v) :
    Primrec (fun x => DependentArguments.motiveType (ds x) (f x) (v x)) := by
  unfold DependentArguments.motiveType
  primrec

@[primrec] theorem recursorType_rule {ds : α → List VExpr} {f m : α → VExpr}
    (hd : Primrec ds) (hf : Primrec f) (hm : Primrec m) :
    Primrec (fun x => DependentArguments.recursorType (ds x) (f x) (m x)) := by
  unfold DependentArguments.recursorType DependentArguments.fiberArrow
  primrec

end Rules

end VibeMath.Research.DependentComputability
