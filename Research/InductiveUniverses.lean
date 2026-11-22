import Research.LevelEquivalenceComputability

/-! Universe tests required by inductive declaration checking.
The zero/nonzero tests agree structurally with native Lean. The field-bound
test decides semantic universe order using the proved level-equivalence checker.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveUniverses

/-- Whether the level is zero for every universe assignment. -/
def alwaysZero : VLevel → Bool
  | .zero => true
  | .succ _ | .param _ => false
  | .max a b => alwaysZero a && alwaysZero b
  | .imax _ b => alwaysZero b

/-- Whether the level is positive for every universe assignment. -/
def neverZero : VLevel → Bool
  | .zero | .param _ => false
  | .succ _ => true
  | .max a b => neverZero a || neverZero b
  | .imax _ b => neverZero b

theorem native_alwaysZero (u : VLevel) : (LevelDecision.native u).isAlwaysZero = alwaysZero u := by
  induction u <;> simp only [LevelDecision.native, Lean.Level.isAlwaysZero, alwaysZero, *]

theorem native_neverZero (u : VLevel) : (LevelDecision.native u).isNeverZero = neverZero u := by
  induction u <;> simp only [LevelDecision.native, Lean.Level.isNeverZero, neverZero, *]

theorem alwaysZero_sound {u : VLevel} (h : alwaysZero u = true) : ∀ ls, u.eval ls = 0 := by
  induction u with
  | zero => intro ls; rfl
  | succ | param => cases h
  | max a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro ls
    simp only [VLevel.eval, iha ha ls, ihb hb ls, Nat.max_self]
  | imax a b _ ihb =>
    intro ls
    simp [VLevel.eval, ihb h ls, Lean.Nat.imax]

theorem not_alwaysZero_witness {u : VLevel} (h : alwaysZero u = false) : ∃ ls, 0 < u.eval ls := by
  induction u with
  | zero => cases h
  | succ a => exact ⟨[], by simp [VLevel.eval]⟩
  | param i =>
    refine ⟨List.replicate (i + 1) 1, ?_⟩
    simp [VLevel.eval, List.getD_eq_getElem?_getD]
  | max a b iha ihb =>
    cases ha : alwaysZero a with
    | false =>
      obtain ⟨ls, hl⟩ := iha ha
      exact ⟨ls, Nat.lt_of_lt_of_le hl (Nat.le_max_left ..)⟩
    | true =>
      have hb : alwaysZero b = false := by simpa only [alwaysZero, ha, Bool.true_and] using h
      obtain ⟨ls, hl⟩ := ihb hb
      exact ⟨ls, Nat.lt_of_lt_of_le hl (Nat.le_max_right ..)⟩
  | imax a b _ ihb =>
    obtain ⟨ls, hl⟩ := ihb h
    refine ⟨ls, ?_⟩
    simpa [VLevel.eval, Lean.Nat.imax, Nat.ne_of_gt hl] using
      Nat.lt_of_lt_of_le hl (Nat.le_max_right (a.eval ls) (b.eval ls))

/-- The Prop test is exact semantic equality with universe zero. -/
theorem alwaysZero_iff (u : VLevel) : alwaysZero u = true ↔ u ≈ .zero := by
  refine ⟨fun h => funext (alwaysZero_sound h), ?_⟩
  intro he
  cases hz : alwaysZero u with
  | true => rfl
  | false =>
    obtain ⟨ls, hls⟩ := not_alwaysZero_witness hz
    have heq := congrFun he ls
    simp only [VLevel.eval] at heq
    omega

private theorem imax_pos (a b : Nat) : 0 < Lean.Nat.imax a b ↔ 0 < b := by
  by_cases hb : b = 0
  · simp [Lean.Nat.imax, hb]
  · simp only [Lean.Nat.imax, hb, ite_false]
    constructor
    · intro _; omega
    · intro h; exact Nat.lt_of_lt_of_le h (Nat.le_max_right a b)

private theorem max_pos (a b : Nat) : 0 < a.max b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inr (by simpa only [ha, Nat.zero_max] using h)
    · exact Or.inl (Nat.pos_of_ne_zero ha)
  · rintro (h | h)
    · exact Nat.lt_of_lt_of_le h (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le h (Nat.le_max_right ..)

theorem neverZero_sound {u : VLevel} (h : neverZero u = true) : ∀ ls, 0 < u.eval ls := by
  induction u with
  | zero | param => cases h
  | succ a => intro ls; simp [VLevel.eval]
  | max a b iha ihb =>
    intro ls
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · exact Nat.lt_of_lt_of_le (iha ha ls) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ihb hb ls) (Nat.le_max_right ..)
  | imax a b _ ihb => intro ls; exact (imax_pos ..).mpr (ihb h ls)

theorem neverZero_empty (u : VLevel) : neverZero u = true ↔ 0 < u.eval [] := by
  induction u <;>
    simp only [neverZero, VLevel.eval, Bool.false_eq_true,
      Bool.or_eq_true_iff, List.getD_nil, Nat.lt_irrefl, Nat.zero_lt_succ,
      imax_pos, max_pos, *]

/-- Native nonzero detection is complete for positivity under every assignment. -/
theorem neverZero_iff (u : VLevel) : neverZero u = true ↔ ∀ ls, 0 < u.eval ls :=
  ⟨neverZero_sound, fun h => (neverZero_empty u).mpr (h [])⟩

/-- Decide a field universe bound by comparing the maximum with the target. -/
def leCheck (field result : VLevel) : Bool := LevelDecision.check (.max field result) result

theorem leCheck_iff (field result : VLevel) : leCheck field result = true ↔ field ≤ result := by
  rw [leCheck, LevelDecision.check_iff]
  constructor
  · intro h ls
    have he := congrFun h ls
    exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_of_eq he)
  · intro h
    funext ls
    exact Nat.max_eq_right (h ls)

/-- Impredicative Prop allows arbitrary constructor domains; other results bound every field. -/
def fieldAllowed (field result : VLevel) : Bool := alwaysZero result || leCheck field result

theorem fieldAllowed_iff (field result : VLevel) :
    fieldAllowed field result = true ↔ result ≈ .zero ∨ field ≤ result := by
  simp only [fieldAllowed, Bool.or_eq_true_iff, alwaysZero_iff, leCheck_iff]

theorem alwaysZero_primrec : Primrec alwaysZero := by
  have h := LevelCoding.fold_primrec (fun _ : Unit => true) (fun _ _ => false)
    (fun _ _ => false) (fun _ p => p.1 && p.2) (fun _ p => p.2)
    (Primrec.const true) (Primrec.const false) (Primrec.const false)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)
  apply (h.comp (Primrec.const ()) Primrec.id).of_eq
  intro u
  dsimp only [id]
  induction u <;> simp only [LevelCoding.fold, alwaysZero, *]

theorem neverZero_primrec : Primrec neverZero := by
  have h := LevelCoding.fold_primrec (fun _ : Unit => false) (fun _ _ => false)
    (fun _ _ => true) (fun _ p => p.1 || p.2) (fun _ p => p.2)
    (Primrec.const false) (Primrec.const false) (Primrec.const true)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)
  apply (h.comp (Primrec.const ()) Primrec.id).of_eq
  intro u
  dsimp only [id]
  induction u <;> simp only [LevelCoding.fold, neverZero, *]

theorem leCheck_primrec : Primrec₂ leCheck :=
  LevelSmallModel.normalizer_check_primrec.comp LevelCoding.max_primrec Primrec.snd

/-- All constructor universe bounds, including the Prop exception, are primitive recursive. -/
theorem fieldAllowed_primrec : Primrec₂ fieldAllowed :=
  Primrec.or.comp (alwaysZero_primrec.comp Primrec.snd) leCheck_primrec

end VibeMath.Research.InductiveUniverses
