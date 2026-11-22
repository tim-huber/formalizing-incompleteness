import Research.NameCoding
import Research.LevelRecursion
import Lean4Lean.Theory.VExpr

/-! A concrete, checked numerical encoding of the full core expression syntax. -/

open Lean4Lean

namespace VibeMath.Research.ExprCoding

/-- Encode the six expression constructors by residues modulo six; binary nodes use `Nat.pair`, and
constant nodes pair the name and universe-list codes. -/
def encode : VExpr → Nat
  | .bvar i => 6 * i
  | .sort u => 6 * Encodable.encode u + 1
  | .const n us => 6 * Nat.pair (Encodable.encode n) (Encodable.encode us) + 2
  | .app f a => 6 * Nat.pair (encode f) (encode a) + 3
  | .lam a b => 6 * Nat.pair (encode a) (encode b) + 4
  | .forallE a b => 6 * Nat.pair (encode a) (encode b) + 5

/-- Reconstruct a binary expression node: tag three is application, four is lambda, and the
remaining binary tag is forall. -/
def binary (tag : Nat) (a b : VExpr) : VExpr :=
  if tag = 3 then .app a b else if tag = 4 then .lam a b else .forallE a b

/-- Decode an expression code by its tag and recursively smaller unpaired payloads; invalid name or
level-list encodings return `none`. -/
def decode (n : Nat) : Option VExpr :=
  if hn : n = 0 then some (.bvar 0)
  else if n % 6 = 0 then some (.bvar (n / 6))
  else if n % 6 = 1 then some (.sort (LevelCoding.decode (n / 6)))
  else if n % 6 = 2 then do
    let name ← Encodable.decode₂ Lean.Name (n / 6).unpair.1
    let levels ← Encodable.decode₂ (List VLevel) (n / 6).unpair.2
    pure (.const name levels)
  else do
    let a ← decode (n / 6).unpair.1
    let b ← decode (n / 6).unpair.2
    pure (binary (n % 6) a b)
termination_by n
decreasing_by
  all_goals
    have hq : n / 6 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    first
    | exact Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq
    | exact Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq

@[simp] theorem decode_encode (e : VExpr) : decode (encode e) = some e := by
  induction e with
  | bvar i =>
    by_cases hi : i = 0
    · subst i; simp [encode, decode]
    · have hn : 6 * i ≠ 0 := by omega
      simp [encode, decode, hn]
  | sort u => simp [encode, decode, Nat.add_div]
  | const n us => simp [encode, decode, Nat.add_div]
  | app f a ihf iha => simp [encode, decode, Nat.add_div, ihf, iha, binary]
  | lam a b iha ihb => simp [encode, decode, Nat.add_div, iha, ihb, binary]
  | forallE a b iha ihb => simp [encode, decode, Nat.add_div, iha, ihb, binary]

theorem encode_decode {n : Nat} {e : VExpr} (h : decode n = some e) : encode e = n := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    rw [decode] at h
    split_ifs at h with hn h0 h1 h2
    · cases h; simp [encode, hn]
    · cases h; simp only [encode]; omega
    · cases h
      simp only [encode, LevelCoding.encodable_encode, LevelCoding.encode_decode]
      omega
    · obtain ⟨name, hn, hh⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨levels, hl, he⟩ := Option.bind_eq_some_iff.mp hh
      cases he
      have en := Encodable.decode₂_eq_some.mp hn
      have el := Encodable.decode₂_eq_some.mp hl
      simp only [encode, en, el, Nat.pair_unpair]
      omega
    · obtain ⟨a, ha, hh⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp hh
      cases he
      have hq : n / 6 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have ea := ih _ (Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq) ha
      have eb := ih _ (Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq) hb
      simp only [binary]
      split_ifs <;> simp only [encode, ea, eb, Nat.pair_unpair] <;> omega

instance instEncodableVExpr : Encodable VExpr := ⟨encode, decode, decode_encode⟩

/-- Recognize the image of `encode` without constructing the decoded expression. -/
def valid (n : Nat) : Bool :=
  if hn : n = 0 then true
  else if n % 6 = 0 then true
  else if n % 6 = 1 then true
  else if n % 6 = 2 then
    (Encodable.decode₂ Lean.Name (n / 6).unpair.1).isSome &&
      (Encodable.decode₂ (List VLevel) (n / 6).unpair.2).isSome
  else valid (n / 6).unpair.1 && valid (n / 6).unpair.2
termination_by n
decreasing_by
  all_goals
    have hq : n / 6 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    first
    | exact Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq
    | exact Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq

theorem valid_decode (n : Nat) : valid n = (decode n).isSome := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [valid, decode]
    split_ifs with hn h0 h1 h2
    · rfl
    · rfl
    · rfl
    · cases Encodable.decode₂ Lean.Name (n / 6).unpair.1 <;>
        cases Encodable.decode₂ (List VLevel) (n / 6).unpair.2 <;> rfl
    · have hq : n / 6 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [ih _ (Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq),
        ih _ (Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq)]
      cases decode (n / 6).unpair.1 <;> cases decode (n / 6).unpair.2 <;> rfl

private def validationStep (_ : Unit) (rs : List Bool) : Option Bool := some (
  if rs.length = 0 then true
  else if rs.length % 6 = 0 then true
  else if rs.length % 6 = 1 then true
  else if rs.length % 6 = 2 then
    (Encodable.decode₂ Lean.Name (rs.length / 6).unpair.1).isSome &&
      (Encodable.decode₂ (List VLevel) (rs.length / 6).unpair.2).isSome
  else rs.getD (rs.length / 6).unpair.1 false && rs.getD (rs.length / 6).unpair.2 false)

private theorem validationStep_primrec : Primrec₂ validationStep := by
  unfold validationStep
  apply Primrec.option_some.comp
  apply Primrec.ite (by primrec) (Primrec.const true)
  apply Primrec.ite (by primrec) (Primrec.const true)
  apply Primrec.ite (by primrec) (Primrec.const true)
  apply Primrec.ite (by primrec)
  · apply Primrec.and.comp
    · apply Primrec.option_isSome.comp
      apply Primrec.decode₂.comp
      primrec
    · apply Primrec.option_isSome.comp
      apply Primrec.decode₂.comp
      primrec
  · apply Primrec.and.comp <;> primrec

theorem valid_primrec : Primrec valid := by
  have h := Primrec.nat_strong_rec (fun _ : Unit => valid) validationStep_primrec (by
    intro a n
    simp only [validationStep, List.length_map, List.length_range]
    rw [valid]
    split_ifs with hn h0 h1 h2
    · rfl
    · rfl
    · rfl
    · rfl
    · have hq : n / 6 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hl := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq
      have hr := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq
      simp [List.getD_eq_getElem?_getD, hl, hr])
  exact h.comp (Primrec.const ()) Primrec.id

instance instPrimcodableVExpr : Primcodable VExpr where
  prim := Primrec.nat_iff.mp <|
    (Primrec.cond valid_primrec Primrec.succ (Primrec.const 0)).of_eq fun n => by
      change (bif valid n then n + 1 else 0) = Encodable.encode (decode n)
      rw [valid_decode]
      cases hd : decode n with
      | none => rfl
      | some e =>
        change n + 1 = encode e + 1
        rw [encode_decode hd]

theorem encode_primrec : Primrec encode := Primrec.encode

theorem decode_primrec : Primrec decode := Primrec.decode

theorem bvar_primrec : Primrec VExpr.bvar := by
  apply Primrec.encode_iff.mp
  change Primrec (fun i : Nat => 6 * i)
  exact Primrec.nat_mul.comp (Primrec.const 6) Primrec.id

theorem sort_primrec : Primrec VExpr.sort := by
  apply Primrec.encode_iff.mp
  change Primrec (fun u : VLevel => 6 * Encodable.encode u + 1)
  primrec

theorem const_primrec : Primrec₂ VExpr.const := by
  apply Primrec₂.encode_iff.mp
  change Primrec (fun p : Lean.Name × List VLevel =>
    6 * Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 2)
  primrec

theorem app_primrec : Primrec₂ VExpr.app := by
  apply Primrec₂.encode_iff.mp
  change Primrec (fun p : VExpr × VExpr =>
    6 * Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 3)
  primrec

theorem lam_primrec : Primrec₂ VExpr.lam := by
  apply Primrec₂.encode_iff.mp
  change Primrec (fun p : VExpr × VExpr =>
    6 * Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 4)
  primrec

theorem forallE_primrec : Primrec₂ VExpr.forallE := by
  apply Primrec₂.encode_iff.mp
  change Primrec (fun p : VExpr × VExpr =>
    6 * Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 5)
  primrec

end VibeMath.Research.ExprCoding
