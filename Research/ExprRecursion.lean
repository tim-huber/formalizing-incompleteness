import Research.ExprCoding

/-! Effective case analysis and structural recursion for core expressions. -/

open Lean4Lean

namespace VibeMath.Research.ExprCoding

@[simp] theorem encodable_encode (e : VExpr) : Encodable.encode e = encode e := rfl

theorem cases_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (b : α → Nat → σ) (s : α → VLevel → σ)
    (c : α → Lean.Name × List VLevel → σ) (a l f : α → VExpr × VExpr → σ)
    (hb : Primrec₂ b) (hs : Primrec₂ s) (hc : Primrec₂ c)
    (ha : Primrec₂ a) (hl : Primrec₂ l) (hf : Primrec₂ f) :
    Primrec₂ (fun x (e : VExpr) => match e with
      | .bvar i => b x i
      | .sort u => s x u
      | .const n us => c x (n, us)
      | .app u v => a x (u, v)
      | .lam u v => l x (u, v)
      | .forallE u v => f x (u, v)) := by
  let tag : α × VExpr → Nat := fun x => encode x.2 % 6
  let payload : α × VExpr → Nat := fun x => encode x.2 / 6
  have ht : Primrec tag := Primrec.nat_mod.comp (encode_primrec.comp Primrec.snd) (Primrec.const 6)
  have hp : Primrec payload := Primrec.nat_div.comp (encode_primrec.comp Primrec.snd) (Primrec.const 6)
  let leftCode : α × VExpr → Nat := fun x => (payload x).unpair.1
  let rightCode : α × VExpr → Nat := fun x => (payload x).unpair.2
  have hleft : Primrec leftCode := Primrec.fst.comp (Primrec.unpair.comp hp)
  have hright : Primrec rightCode := Primrec.snd.comp (Primrec.unpair.comp hp)
  let names : α × VExpr → Lean.Name × List VLevel := fun x =>
    ((Encodable.decode₂ Lean.Name (leftCode x)).getD .anonymous,
      (Encodable.decode₂ (List VLevel) (rightCode x)).getD [])
  have hn : Primrec names :=
    (Primrec.option_getD.comp (Primrec.decode₂.comp hleft) (Primrec.const Lean.Name.anonymous)).pair
      (Primrec.option_getD.comp (Primrec.decode₂.comp hright) (Primrec.const []))
  let exprs : α × VExpr → VExpr × VExpr := fun x =>
    ((decode (leftCode x)).getD default, (decode (rightCode x)).getD default)
  have he : Primrec exprs :=
    (Primrec.option_getD.comp (decode_primrec.comp hleft) (Primrec.const default)).pair
      (Primrec.option_getD.comp (decode_primrec.comp hright) (Primrec.const default))
  have h : Primrec (fun x : α × VExpr =>
      if tag x = 0 then b x.1 (payload x)
      else if tag x = 1 then s x.1 (LevelCoding.decode (payload x))
      else if tag x = 2 then c x.1 (names x)
      else if tag x = 3 then a x.1 (exprs x)
      else if tag x = 4 then l x.1 (exprs x)
      else f x.1 (exprs x)) := by
    apply Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (hb.comp Primrec.fst hp)
    apply Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
      (hs.comp Primrec.fst (LevelCoding.decode_primrec.comp hp))
    apply Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (hc.comp Primrec.fst hn)
    apply Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (ha.comp Primrec.fst he)
    exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 4))
      (hl.comp Primrec.fst he) (hf.comp Primrec.fst he)
  apply h.of_eq
  rintro ⟨x, e⟩
  cases e <;> simp [tag, payload, leftCode, rightCode, names, exprs, encode, Nat.add_div]

/-- Immediate expression subterms in domain/function-first order; leaves have no children. -/
def children : VExpr → List VExpr
  | .bvar _ | .sort _ | .const _ _ => []
  | .app a b | .lam a b | .forallE a b => [a, b]

theorem children_primrec : Primrec children := by
  have h := cases_primrec (fun _ : Unit => fun _ => ([] : List VExpr))
    (fun _ _ => []) (fun _ _ => []) (fun _ p => [p.1, p.2])
    (fun _ p => [p.1, p.2]) (fun _ p => [p.1, p.2])
    (by primrec) (by primrec) (by primrec) (by primrec) (by primrec) (by primrec)
  exact (h.comp (Primrec.const ()) Primrec.id).of_eq fun e => by cases e <;> rfl

theorem child_code_lt {e child : VExpr} (h : child ∈ children e) :
    encode child < encode e := by
  cases e with
  | bvar | sort | const => simp [children] at h
  | app a b | lam a b | forallE a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    have hl := Nat.left_le_pair (encode a) (encode b)
    have hr := Nat.right_le_pair (encode a) (encode b)
    rcases h with rfl | rfl <;> simp only [encode] <;> omega

theorem recursion_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α → VExpr → σ) {step : α → VExpr × List σ → Option σ}
    (hs : Primrec₂ step)
    (he : ∀ a e, step a (e, (children e).map (f a)) = some (f a e)) :
    Primrec₂ f :=
  Primrec.nat_omega_rec f (encode_primrec.comp₂ Primrec₂.right)
    (children_primrec.comp₂ Primrec₂.right) hs
    (fun _ _ _ h => child_code_lt h) he

/-- Parameters may change when recursing under a binder. Only the expression
component must decrease to an immediate subexpression. -/
theorem recursive_calls_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α × VExpr → σ) {calls : α × VExpr → List (α × VExpr)}
    {step : (α × VExpr) → List σ → Option σ}
    (hc : Primrec calls) (hs : Primrec₂ step)
    (hd : ∀ x y, y ∈ calls x → y.2 ∈ children x.2)
    (he : ∀ x, step x ((calls x).map f) = some (f x)) : Primrec f :=
  Primrec.nat_omega_rec' f (encode_primrec.comp Primrec.snd) hc hs
    (fun x y h => child_code_lt (hd x y h)) he

end VibeMath.Research.ExprCoding
