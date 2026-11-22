import Research.LevelCoding

/-! Primitive recursion over the actual universe-expression datatype. -/

open Lean4Lean

namespace VibeMath.Research.LevelCoding

theorem decode_primrec : Primrec decode := by
  exact (Primrec.ofNat VLevel).of_eq fun _ => rfl

theorem cases_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (z : α → σ) (p : α → Nat → σ) (s : α → VLevel → σ)
    (m im : α → VLevel × VLevel → σ)
    (hz : Primrec z) (hp : Primrec₂ p) (hs : Primrec₂ s)
    (hm : Primrec₂ m) (hi : Primrec₂ im) :
    Primrec₂ (fun a (u : VLevel) => match u with
      | .zero => z a
      | .param i => p a i
      | .succ v => s a v
      | .max v w => m a (v, w)
      | .imax v w => im a (v, w)) := by
  let code : α × VLevel → Nat := fun x => Encodable.encode x.2
  let payload : α × VLevel → Nat := fun x => (code x - 1) / 4
  have hc : Primrec code := Primrec.encode.comp Primrec.snd
  have hq : Primrec payload :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) (Primrec.const 4)
  have ht : Primrec (fun x => (code x - 1) % 4) :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) (Primrec.const 4)
  have hd : Primrec (fun x => decode (payload x)) := decode_primrec.comp hq
  have hl : Primrec (fun x => decode (payload x).unpair.1) :=
    decode_primrec.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
  have hr : Primrec (fun x => decode (payload x).unpair.2) :=
    decode_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp hq))
  have h : Primrec (fun x : α × VLevel =>
      if code x = 0 then z x.1
      else if (code x - 1) % 4 = 0 then p x.1 (payload x)
      else if (code x - 1) % 4 = 1 then s x.1 (decode (payload x))
      else if (code x - 1) % 4 = 2 then
        m x.1 (decode (payload x).unpair.1, decode (payload x).unpair.2)
      else im x.1 (decode (payload x).unpair.1, decode (payload x).unpair.2)) := by
    apply Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (hz.comp Primrec.fst)
    apply Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (hp.comp Primrec.fst hq)
    apply Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (hs.comp Primrec.fst hd)
    exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 2))
      (hm.comp Primrec.fst (hl.pair hr)) (hi.comp Primrec.fst (hl.pair hr))
  apply h.of_eq
  rintro ⟨a, u⟩
  cases u <;> simp [code, payload, encode, Nat.add_div]

/-- Immediate recursive sublevels, in left-to-right order; zero and parameters have no children. -/
def children : VLevel → List VLevel
  | .zero | .param _ => []
  | .succ u => [u]
  | .max u v | .imax u v => [u, v]

theorem children_primrec : Primrec children := by
  have h := cases_primrec (fun _ : Unit => ([] : List VLevel))
    (fun _ _ => []) (fun _ u => [u]) (fun _ p => [p.1, p.2])
    (fun _ p => [p.1, p.2]) (by primrec) (by primrec) (by primrec)
    (by primrec) (by primrec)
  exact (h.comp (Primrec.const ()) Primrec.id).of_eq fun u => by cases u <;> rfl

theorem child_code_lt {u v : VLevel} (h : v ∈ children u) : encode v < encode u := by
  cases u with
  | zero | param => simp [children] at h
  | succ u => simp only [children, List.mem_singleton] at h; subst v; simp [encode]; omega
  | max u w | imax u w =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    have hl := Nat.left_le_pair (encode u) (encode w)
    have hr := Nat.right_le_pair (encode u) (encode w)
    rcases h with rfl | rfl <;> simp only [encode] <;> omega

theorem recursion_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α → VLevel → σ) {step : α → VLevel × List σ → Option σ}
    (hs : Primrec₂ step)
    (he : ∀ a u, step a (u, (children u).map (f a)) = some (f a u)) :
    Primrec₂ f :=
  Primrec.nat_omega_rec f (Primrec.encode.comp₂ Primrec₂.right)
    (children_primrec.comp₂ Primrec₂.right) hs
    (fun _ _ _ h => child_code_lt h) he

/-- Fold universe syntax while passing the same auxiliary parameter to each recursive call. -/
def fold {α σ : Type*} (z : α → σ) (p : α → Nat → σ)
    (s : α → σ → σ) (m im : α → σ × σ → σ) (a : α) : VLevel → σ
  | .zero => z a
  | .param i => p a i
  | .succ u => s a (fold z p s m im a u)
  | .max u v => m a (fold z p s m im a u, fold z p s m im a v)
  | .imax u v => im a (fold z p s m im a u, fold z p s m im a v)

theorem fold_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (z : α → σ) (p : α → Nat → σ) (s : α → σ → σ)
    (m im : α → σ × σ → σ)
    (hz : Primrec z) (hp : Primrec₂ p) (hs : Primrec₂ s)
    (hm : Primrec₂ m) (hi : Primrec₂ im) :
    Primrec₂ (fold z p s m im) := by
  let resultAt (k : Nat) (x : α × List σ) := x.2[k]?.getD (z x.1)
  have ha (k : Nat) : Primrec (resultAt k) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.const k)) (hz.comp Primrec.fst)
  let step (x : α × List σ) (u : VLevel) := some (match u with
    | .zero => z x.1
    | .param i => p x.1 i
    | .succ _ => s x.1 (resultAt 0 x)
    | .max _ _ => m x.1 (resultAt 0 x, resultAt 1 x)
    | .imax _ _ => im x.1 (resultAt 0 x, resultAt 1 x))
  have hstep : Primrec₂ step := Primrec.option_some.comp₂ <|
    cases_primrec (fun x : α × List σ => z x.1)
      (fun x i => p x.1 i) (fun x _ => s x.1 (resultAt 0 x))
      (fun x _ => m x.1 (resultAt 0 x, resultAt 1 x))
      (fun x _ => im x.1 (resultAt 0 x, resultAt 1 x))
      (hz.comp Primrec.fst)
      (hp.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      ((hs.comp Primrec.fst (ha 0)).comp₂ Primrec₂.left)
      ((hm.comp Primrec.fst ((ha 0).pair (ha 1))).comp₂ Primrec₂.left)
      ((hi.comp Primrec.fst ((ha 0).pair (ha 1))).comp₂ Primrec₂.left)
  apply recursion_primrec (fold z p s m im)
    (step := fun a x => step (a, x.2) x.1)
  · exact hstep.comp₂
      (Primrec₂.pair.comp₂ Primrec₂.left (Primrec.snd.comp₂ Primrec₂.right))
      (Primrec.fst.comp₂ Primrec₂.right)
  · intro a u
    cases u <;> simp [step, children, resultAt, fold]

end VibeMath.Research.LevelCoding
