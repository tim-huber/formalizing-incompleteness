import Research.LevelDecision
import Foundation.Vorspiel.Computability.Primrec

/-!
An explicit numerical coding of universe expressions. The coding is a bijection,
so every natural number decodes; no choice of an unspecified enumeration is used.
-/

open Lean4Lean

namespace VibeMath.Research.LevelCoding

/-- A bijective universe encoding: zero has code zero; parameters, successors, maxima, and imax
nodes occupy four successor residue classes with paired binary payloads. -/
def encode : VLevel → Nat
  | .zero => 0
  | .param i => 4 * i + 1
  | .succ u => 4 * encode u + 2
  | .max u v => 4 * Nat.pair (encode u) (encode v) + 3
  | .imax u v => 4 * Nat.pair (encode u) (encode v) + 4

/-- Invert the universe encoding by the successor residue class, recursively decoding strictly
smaller payloads. -/
def decode : Nat → VLevel
  | 0 => .zero
  | n + 1 =>
    if n % 4 = 0 then .param (n / 4)
    else if n % 4 = 1 then .succ (decode (n / 4))
    else if n % 4 = 2 then
      .max (decode (n / 4).unpair.1) (decode (n / 4).unpair.2)
    else .imax (decode (n / 4).unpair.1) (decode (n / 4).unpair.2)
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
    | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le _) (Nat.div_le_self _ _))
    | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _) (Nat.div_le_self _ _))

@[simp] theorem decode_encode (u : VLevel) : decode (encode u) = u := by
  induction u with
  | zero => simp [encode, decode]
  | param i => simp [encode, decode]
  | succ u ih => simp [encode, show 4 * encode u + 2 = (4 * encode u + 1) + 1 by omega,
      decode, Nat.add_div, ih]
  | max u v ihu ihv =>
    simp [encode, show 4 * Nat.pair (encode u) (encode v) + 3 =
      (4 * Nat.pair (encode u) (encode v) + 2) + 1 by omega, decode, Nat.add_div, ihu, ihv]
  | imax u v ihu ihv =>
    simp [encode, show 4 * Nat.pair (encode u) (encode v) + 4 =
      (4 * Nat.pair (encode u) (encode v) + 3) + 1 by omega, decode, Nat.add_div, ihu, ihv]

@[simp] theorem encode_decode (n : Nat) : encode (decode n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [encode, decode]
    | succ n =>
      have hq : n / 4 < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self _ _)
      have hl : (n / 4).unpair.1 < n + 1 :=
        Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hq
      have hr : (n / 4).unpair.2 < n + 1 :=
        Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hq
      rw [decode]
      split_ifs with h0 h1 h2
      · simp only [encode]; omega
      · simp only [encode, ih _ hq]; omega
      · simp only [encode, ih _ hl, ih _ hr, Nat.pair_unpair]; omega
      · simp only [encode, ih _ hl, ih _ hr, Nat.pair_unpair]; omega

/-- The proved bijection between core universe expressions and natural numbers. -/
def equivalence : VLevel ≃ Nat := ⟨encode, decode, decode_encode, encode_decode⟩

instance instDenumerableVLevel : Denumerable VLevel := Denumerable.mk' equivalence

@[simp] theorem encodable_encode (u : VLevel) : Encodable.encode u = encode u := rfl

theorem param_primrec : Primrec VLevel.param := by
  apply Primrec.encode_iff.mp
  change Primrec (fun i : Nat => 4 * i + 1)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
    (Primrec.const 1)

theorem succ_primrec : Primrec VLevel.succ := by
  apply Primrec.encode_iff.mp
  change Primrec (fun u : VLevel => 4 * Encodable.encode u + 2)
  primrec

theorem max_primrec : Primrec₂ VLevel.max := by
  apply Primrec₂.encode_iff.mp
  change Primrec₂ (fun u v : VLevel =>
    4 * Nat.pair (Encodable.encode u) (Encodable.encode v) + 3)
  exact (by primrec : Primrec fun p : VLevel × VLevel =>
    4 * Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 3)

theorem imax_primrec : Primrec₂ VLevel.imax := by
  apply Primrec₂.encode_iff.mp
  change Primrec₂ (fun u v : VLevel =>
    4 * Nat.pair (Encodable.encode u) (Encodable.encode v) + 4)
  exact (by primrec : Primrec fun p : VLevel × VLevel =>
    4 * Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 4)

end VibeMath.Research.LevelCoding
