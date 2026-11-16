import Research.KernelChecks
import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-!
Kernel-checked native proofs of the seventeen translated arithmetic sentences.
These check the actual source formulas and their translation. They are not
values of PeanoMinusBase.Proofs: that requires proof terms checked in the
formal object environment, whose safe declaration history remains unfinished.
-/

open FFL FFL.FirstOrder

namespace VibeMath.Research.NativeArithmeticChecks

open Arithmetic.PeanoMinus KernelChecks

theorem addZero : arithmetic% Axiom.addZero := Nat.add_zero

theorem addAssoc : arithmetic% Axiom.addAssoc := Nat.add_assoc

theorem addComm : arithmetic% Axiom.addComm := Nat.add_comm

theorem addEqOfLt : arithmetic% Axiom.addEqOfLt := by
  intro x y
  by_cases h : x < y
  · right
    refine ⟨y - x, ?_, ?_⟩
    · change y - x < y + 1
      omega
    · exact Nat.add_sub_of_le (Nat.le_of_lt h)
  · exact Or.inl h

theorem zeroLe : arithmetic% Axiom.zeroLe := by
  intro x
  cases x with
  | zero => exact Or.inl rfl
  | succ x => exact Or.inr (Nat.zero_lt_succ x)

theorem zeroLtOne : arithmetic% Axiom.zeroLtOne := Nat.zero_lt_succ 0

theorem oneLeOfZeroLt : arithmetic% Axiom.oneLeOfZeroLt := by
  intro x
  change ¬0 < x ∨ 1 = x ∨ 1 < x
  omega

theorem addLtAdd : arithmetic% Axiom.addLtAdd := by
  intro x y z
  by_cases h : x < y
  · exact Or.inr (Nat.add_lt_add_right h z)
  · exact Or.inl h

theorem mulZero : arithmetic% Axiom.mulZero := Nat.mul_zero

theorem mulOne : arithmetic% Axiom.mulOne := Nat.mul_one

theorem mulAssoc : arithmetic% Axiom.mulAssoc := Nat.mul_assoc

theorem mulComm : arithmetic% Axiom.mulComm := Nat.mul_comm

theorem mulLtMul : arithmetic% Axiom.mulLtMul := by
  intro x y z
  by_cases hxy : x < y
  · by_cases hz : 0 < z
    · exact Or.inr (Nat.mul_lt_mul_of_pos_right hxy hz)
    · exact Or.inl (Or.inr hz)
  · exact Or.inl (Or.inl hxy)

theorem distr : arithmetic% Axiom.distr := Nat.mul_add

theorem ltIrrefl : arithmetic% Axiom.ltIrrefl := Nat.lt_irrefl

theorem ltTrans : arithmetic% Axiom.ltTrans := by
  intro x y z
  by_cases hxy : x < y
  · by_cases hyz : y < z
    · exact Or.inr (Nat.lt_trans hxy hyz)
    · exact Or.inl (Or.inr hyz)
  · exact Or.inl (Or.inl hxy)

theorem ltTri : arithmetic% Axiom.ltTri := Nat.lt_trichotomy

end VibeMath.Research.NativeArithmeticChecks
