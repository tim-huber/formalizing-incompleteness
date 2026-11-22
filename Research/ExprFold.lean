import Research.ExprRecursion

/-! Structural folds that update parameters when crossing a binder. -/

open Lean4Lean

namespace VibeMath.Research.ExprCoding

/-- Fold expression syntax with an auxiliary state; `enter` updates that state only when descending
into a binder's body. -/
def fold {α σ : Type*} (enter : α → α)
    (bv : α → Nat → σ) (so : α → VLevel → σ)
    (co : α → Lean.Name × List VLevel → σ)
    (ap la fa : α → σ × σ → σ) (x : α) : VExpr → σ
  | .bvar i => bv x i
  | .sort u => so x u
  | .const n us => co x (n, us)
  | .app a b => ap x (fold enter bv so co ap la fa x a, fold enter bv so co ap la fa x b)
  | .lam a b => la x (fold enter bv so co ap la fa x a, fold enter bv so co ap la fa (enter x) b)
  | .forallE a b => fa x (fold enter bv so co ap la fa x a, fold enter bv so co ap la fa (enter x) b)

/-- List recursive fold calls with their auxiliary states, applying `enter` to binder bodies but not
domains. -/
def binderCalls {α : Type*} (enter : α → α) (x : α × VExpr) : List (α × VExpr) :=
  match x.2 with
  | .bvar _ | .sort _ | .const _ _ => []
  | .app a b => [(x.1, a), (x.1, b)]
  | .lam a b | .forallE a b => [(x.1, a), (enter x.1, b)]

theorem binderCalls_primrec {α : Type*} [Primcodable α] {enter : α → α}
    (he : Primrec enter) : Primrec (binderCalls enter) := by
  have branch : Primrec₂ (fun (x : α) (p : VExpr × VExpr) => [(x, p.1), (enter x, p.2)]) := by
    apply Primrec.list_cons.comp
    · exact Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
    · exact Primrec.list_cons.comp
        ((he.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)) (Primrec.const [])
  exact cases_primrec (fun (_ : α) (_ : Nat) => ([] : List (α × VExpr)))
    (fun _ _ => []) (fun _ _ => []) (fun x p => [(x, p.1), (x, p.2)])
    (fun x p => [(x, p.1), (enter x, p.2)]) (fun x p => [(x, p.1), (enter x, p.2)])
    (by primrec) (by primrec) (by primrec) (by primrec) branch branch

theorem binderCalls_children {α : Type*} (enter : α → α) (x y : α × VExpr)
    (h : y ∈ binderCalls enter x) : y.2 ∈ children x.2 := by
  rcases x with ⟨x, e⟩
  cases e <;> simp only [binderCalls, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl <;> simp [children]

theorem fold_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (d : σ) (enter : α → α) (bv : α → Nat → σ) (so : α → VLevel → σ)
    (co : α → Lean.Name × List VLevel → σ) (ap la fa : α → σ × σ → σ)
    (he : Primrec enter) (hb : Primrec₂ bv) (hs : Primrec₂ so) (hc : Primrec₂ co)
    (ha : Primrec₂ ap) (hl : Primrec₂ la) (hf : Primrec₂ fa) :
    Primrec₂ (fold enter bv so co ap la fa) := by
  let resultAt (k : Nat) (x : α × List σ) := x.2.getD k d
  have hr (k : Nat) : Primrec (resultAt k) := (Primrec.list_getD d).comp Primrec.snd (Primrec.const k)
  have binaryBranch (op : α → σ × σ → σ) (ho : Primrec₂ op) :
      Primrec₂ (fun (x : α × List σ) (_ : VExpr × VExpr) => op x.1 (resultAt 0 x, resultAt 1 x)) :=
    (ho.comp Primrec.fst ((hr 0).pair (hr 1))).comp₂ Primrec₂.left
  let step (x : α × List σ) (e : VExpr) := some (match e with
    | .bvar i => bv x.1 i
    | .sort u => so x.1 u
    | .const n us => co x.1 (n, us)
    | .app _ _ => ap x.1 (resultAt 0 x, resultAt 1 x)
    | .lam _ _ => la x.1 (resultAt 0 x, resultAt 1 x)
    | .forallE _ _ => fa x.1 (resultAt 0 x, resultAt 1 x))
  have hstep : Primrec₂ step := Primrec.option_some.comp₂ <|
    cases_primrec (fun x : α × List σ => bv x.1) (fun x => so x.1) (fun x => co x.1)
      (fun x _ => ap x.1 (resultAt 0 x, resultAt 1 x))
      (fun x _ => la x.1 (resultAt 0 x, resultAt 1 x))
      (fun x _ => fa x.1 (resultAt 0 x, resultAt 1 x))
      (hb.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hs.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hc.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (binaryBranch ap ha) (binaryBranch la hl) (binaryBranch fa hf)
  apply recursive_calls_primrec (fun x => fold enter bv so co ap la fa x.1 x.2)
    (calls := binderCalls enter) (step := fun x rs => step (x.1, rs) x.2)
    (binderCalls_primrec he)
  · exact hstep.comp₂
      (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.left)
  · exact binderCalls_children enter
  · rintro ⟨x, e⟩
    cases e <;> simp [binderCalls, step, resultAt, fold]

end VibeMath.Research.ExprCoding
