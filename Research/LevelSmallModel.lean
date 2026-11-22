import Research.LevelComputability

/-!
A finite-witness argument for universe inequality. Fixing which parameters are
zero turns a universe expression into a maximum of constants and variables
plus natural offsets. This module makes that reduction explicit.
-/

open Lean4Lean

namespace VibeMath.Research.LevelSmallModel

/-- Evaluate a universe expression under a total assignment of natural numbers to parameter indices. -/
def eval (ν : Nat → Nat) : VLevel → Nat
  | .zero => 0
  | .param i => ν i
  | .succ u => eval ν u + 1
  | .max u v => max (eval ν u) (eval ν v)
  | .imax u v => Lean.Nat.imax (eval ν u) (eval ν v)

/-- Maximum number of successor constructors on a path through a universe expression. -/
def height : VLevel → Nat
  | .zero | .param _ => 0
  | .succ u => height u + 1
  | .max u v | .imax u v => max (height u) (height v)

/-- Two assignments agree exactly on which parameter values are zero, the distinction controlling
`imax`. -/
def SameZeros (ν μ : Nat → Nat) : Prop := ∀ i, ν i = 0 ↔ μ i = 0

theorem eval_zero_congr {ν μ : Nat → Nat} (h : SameZeros ν μ) (u : VLevel) :
    eval ν u = 0 ↔ eval μ u = 0 := by
  induction u with
  | zero => rfl
  | param i => exact h i
  | succ u ih => simp [eval]
  | max u v ihu ihv => simp only [eval]; omega
  | imax u v ihu ihv =>
    simp only [eval, Lean.Nat.imax]
    by_cases hv : eval ν v = 0
    · simp [hv, ihv.mp hv]
    · have hv' : eval μ v ≠ 0 := fun he => hv (ihv.mpr he)
      simp [hv, hv']

/-- An optional parameter index paired with a natural-number offset; `none` denotes a constant term. -/
abbrev Term := Option Nat × Nat

/-- Evaluate an affine term as its selected parameter value, or zero, plus its offset. -/
def value (ν : Nat → Nat) (t : Term) : Nat :=
  (t.1.map ν).getD 0 + t.2

/-- Evaluate the maximum of a list of affine terms, taking the empty maximum to be zero. -/
def maximum (ν : Nat → Nat) : List Term → Nat
  | [] => 0
  | t :: ts => max (value ν t) (maximum ν ts)

theorem maximum_le {ν : Nat → Nat} {ts : List Term} {k : Nat} :
    maximum ν ts ≤ k ↔ ∀ t ∈ ts, value ν t ≤ k := by
  induction ts <;> simp [maximum, *]

theorem value_le_maximum {ν : Nat → Nat} {ts : List Term} {t : Term}
    (h : t ∈ ts) : value ν t ≤ maximum ν ts :=
  maximum_le.mp (Nat.le_refl _) t h

theorem maximum_lt {ν : Nat → Nat} {ts : List Term} {k : Nat}
    (hk : 0 < k) (h : ∀ t ∈ ts, value ν t < k) : maximum ν ts < k := by
  induction ts with
  | nil => exact hk
  | cons t ts ih =>
    exact max_lt (h t (by simp)) (ih (fun t ht => h t (by simp [ht])))

theorem maximum_append (ν : Nat → Nat) (xs ys : List Term) :
    maximum ν (xs ++ ys) = max (maximum ν xs) (maximum ν ys) := by
  induction xs <;> simp [maximum, *, max_assoc]

/-- Increment an affine term's offset, leaving its parameter choice unchanged. -/
def raise (t : Term) : Term := (t.1, t.2 + 1)

theorem maximum_raise (ν : Nat → Nat) (ts : List Term) (hne : ts ≠ []) :
    maximum ν (ts.map raise) = maximum ν ts + 1 := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    cases ts with
    | nil => simp [maximum, raise, value, Nat.add_assoc]
    | cons s ss =>
      simp only [List.map_cons, maximum, raise, value]
      have he := ih (by simp)
      simp only [List.map_cons, maximum, raise, value] at he
      rw [he]
      omega

/-- Expand a universe into affine terms, using the assignment's zero pattern to select each `imax`
branch. -/
def terms (ν : Nat → Nat) : VLevel → List Term
  | .zero => [(none, 0)]
  | .param i => [(some i, 0)]
  | .succ u => (terms ν u).map raise
  | .max u v => terms ν u ++ terms ν v
  | .imax u v => if eval ν v = 0 then [(none, 0)] else terms ν u ++ terms ν v

theorem terms_nonempty (ν : Nat → Nat) (u : VLevel) : terms ν u ≠ [] := by
  induction u <;> simp_all [terms]
  split <;> simp_all

theorem terms_correct {ν μ : Nat → Nat} (h : SameZeros ν μ) (u : VLevel) :
    maximum μ (terms ν u) = eval μ u := by
  induction u with
  | zero | param => simp [terms, maximum, value, eval]
  | succ u ih => rw [terms, maximum_raise _ _ (terms_nonempty _ _), ih]; rfl
  | max u v ihu ihv => simp [terms, maximum_append, ihu, ihv, eval]
  | imax u v ihu ihv =>
    have he := eval_zero_congr h v
    by_cases hv : eval ν v = 0
    · simp [terms, hv, eval, Lean.Nat.imax, he.mp hv, maximum, value]
    · have hv' : eval μ v ≠ 0 := fun he' => hv (he.mpr he')
      simp [terms, hv, eval, Lean.Nat.imax, hv', maximum_append, ihu, ihv]

theorem offsets_bounded (ν : Nat → Nat) (u : VLevel) :
    ∀ t ∈ terms ν u, t.2 ≤ height u := by
  induction u with
  | zero | param => simp [terms, height]
  | succ u ih =>
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact Nat.add_le_add_right (ih s hs) 1
  | max u v ihu ihv =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (ihu t ht).trans (Nat.le_max_left _ _)
    · exact (ihv t ht).trans (Nat.le_max_right _ _)
  | imax u v ihu ihv =>
    intro t ht
    simp only [terms] at ht
    split at ht
    · simp_all [height]
    · rcases List.mem_append.mp ht with ht | ht
      · exact (ihu t ht).trans (Nat.le_max_left _ _)
      · exact (ihv t ht).trans (Nat.le_max_right _ _)

/-- Collapse every positive assigned value to one while retaining its zero pattern. -/
def low (ν : Nat → Nat) (i : Nat) : Nat := if ν i = 0 then 0 else 1

theorem low_le (ν : Nat → Nat) (i : Nat) : low ν i ≤ ν i := by
  unfold low
  split <;> omega

theorem low_bound (ν : Nat → Nat) (i : Nat) : low ν i ≤ 1 := by
  unfold low
  split <;> omega

theorem low_zeros (ν : Nat → Nat) : SameZeros ν (low ν) := by
  intro i
  simp [low]

theorem value_mono {ν μ : Nat → Nat} (h : ∀ i, ν i ≤ μ i) (t : Term) :
    value ν t ≤ value μ t := by
  rcases t with ⟨i, c⟩
  cases i with
  | none => exact Nat.le_refl _
  | some i => exact Nat.add_le_add_right (h i) _

theorem maximum_mono {ν μ : Nat → Nat} (h : ∀ i, ν i ≤ μ i) (ts : List Term) :
    maximum ν ts ≤ maximum μ ts := by
  apply maximum_le.mpr
  intro t ht
  exact (value_mono h t).trans (value_le_maximum ht)

theorem bounded_separation (ν : Nat → Nat) (A B : List Term) (H : Nat)
    (hb : ∀ t ∈ B, t.2 ≤ H) (hlt : maximum ν B < maximum ν A) :
    ∃ μ : Nat → Nat, (∀ i, μ i ≤ H + 2) ∧ SameZeros ν μ ∧
      maximum μ B < maximum μ A := by
  classical
  obtain ⟨t, ht, htv⟩ : ∃ t ∈ A, maximum ν B < value ν t := by
    by_contra! hn
    have := maximum_le.mpr hn
    omega
  have low_case (he : value (low ν) t = value ν t) :
      ∃ μ : Nat → Nat, (∀ i, μ i ≤ H + 2) ∧ SameZeros ν μ ∧
        maximum μ B < maximum μ A := by
    refine ⟨low ν, fun i => (low_bound ν i).trans (by omega), low_zeros ν, ?_⟩
    have hB := maximum_mono (low_le ν) B
    have hA := value_le_maximum (ν := low ν) ht
    omega
  rcases t with ⟨i, c⟩
  cases i with
  | none => exact low_case rfl
  | some i =>
    by_cases hz : ν i = 0
    · apply low_case
      simp [value, low, hz]
    · let μ : Nat → Nat := fun j => if j = i then H + 2 else low ν j
      have hμ : SameZeros ν μ := by
        intro j
        by_cases hj : j = i
        · subst j; simp [μ, hz]
        · simp only [μ, ite_eq_right hj]; exact low_zeros ν j
      have hm : ∀ j, μ j ≤ H + 2 := by
        intro j
        dsimp [μ]
        split
        · exact Nat.le_refl _
        · have := low_bound ν j; omega
      refine ⟨μ, hm, hμ, ?_⟩
      have hA : H + 2 + c ≤ maximum μ A := by
        simpa [value, μ] using (value_le_maximum (ν := μ) ht)
      have hB : maximum μ B < H + 2 + c := by
        apply maximum_lt (by omega)
        rintro ⟨j, d⟩ hs
        have hd := hb (j, d) hs
        have hsν := (value_le_maximum (ν := ν) hs).trans_lt htv
        cases j with
        | none => simp only [value, Option.map_none, Option.getD_none, Nat.zero_add]; omega
        | some j =>
          by_cases hj : j = i
          · subst j
            change ν i + d < ν i + c at hsν
            simp [value, μ]
            omega
          · simp only [value, Option.map_some, Option.getD_some, μ, ite_eq_right hj]
            have := low_bound ν j
            omega
      omega

theorem eval_bounded_separation (ν : Nat → Nat) (u v : VLevel)
    (h : eval ν v < eval ν u) :
    ∃ μ : Nat → Nat, (∀ i, μ i ≤ height v + 2) ∧ eval μ v < eval μ u := by
  have hs : SameZeros ν ν := fun _ => Iff.rfl
  obtain ⟨μ, hb, hz, he⟩ := bounded_separation ν (terms ν u) (terms ν v) (height v)
    (offsets_bounded ν v) (by simpa [terms_correct hs] using h)
  exact ⟨μ, hb, by simpa [terms_correct hz] using he⟩

theorem eval_list (ls : List Nat) (u : VLevel) :
    eval (fun i => ls.getD i 0) u = u.eval ls := by
  induction u <;> simp only [eval, VLevel.eval, *]

theorem eval_congr {ν μ : Nat → Nat} {n : Nat}
    (h : ∀ i < n, ν i = μ i) (u : VLevel) (hu : u.WF n) : eval ν u = eval μ u := by
  induction u with
  | zero => rfl
  | param i => exact h i hu
  | succ u ih => exact congrArg (· + 1) (ih hu)
  | max u v ihu ihv => exact congrArg₂ max (ihu hu.1) (ihv hu.2)
  | imax u v ihu ihv => exact congrArg₂ Lean.Nat.imax (ihu hu.1) (ihv hu.2)

/-- Restrict a total parameter assignment to the first `n` indices as a list. -/
def assignment (n : Nat) (ν : Nat → Nat) : List Nat := (List.range n).map ν

theorem assignment_getD {n i : Nat} (ν : Nat → Nat) (hi : i < n) :
    (assignment n ν).getD i 0 = ν i := by
  simp [assignment, List.getD_eq_getElem?_getD, hi]

theorem assignment_eval {n : Nat} (ν : Nat → Nat) (u : VLevel) (hu : u.WF n) :
    u.eval (assignment n ν) = eval ν u := by
  rw [← eval_list]
  exact eval_congr (fun i hi => assignment_getD ν hi) u hu

/-- A parameter bound large enough to evaluate both universe expressions. -/
def assignmentLength (u v : VLevel) : Nat := max (LevelDecision.bound u) (LevelDecision.bound v)

/-- The maximum successor height of the two expressions plus two, sufficient for the proved bounded
comparison. -/
def assignmentBound (u v : VLevel) : Nat := max (height u) (height v) + 2

theorem bounded_inequivalence (u v : VLevel) (hne : ¬u ≈ v) :
    ∃ ls : List Nat, ls.length = assignmentLength u v ∧
      (∀ k ∈ ls, k ≤ assignmentBound u v) ∧ u.eval ls ≠ v.eval ls := by
  classical
  obtain ⟨ls, hls⟩ := not_forall.mp (fun h => hne (VLevel.equiv_def.mpr h))
  have hneq : eval (fun i => ls.getD i 0) u ≠ eval (fun i => ls.getD i 0) v := by
    simpa only [eval_list] using hls
  have witness : ∃ μ : Nat → Nat, (∀ i, μ i ≤ assignmentBound u v) ∧ eval μ u ≠ eval μ v := by
    rcases lt_or_gt_of_ne hneq with h | h
    · obtain ⟨μ, hb, he⟩ := eval_bounded_separation _ v u h
      refine ⟨μ, fun i => (hb i).trans ?_, Nat.ne_of_lt he⟩
      exact Nat.add_le_add_right (Nat.le_max_left _ _) 2
    · obtain ⟨μ, hb, he⟩ := eval_bounded_separation _ u v h
      refine ⟨μ, fun i => (hb i).trans ?_, Nat.ne_of_gt he⟩
      exact Nat.add_le_add_right (Nat.le_max_right _ _) 2
  obtain ⟨μ, hb, he⟩ := witness
  refine ⟨assignment (assignmentLength u v) μ, by simp [assignment], ?_, ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    exact hb i
  · change u.eval (assignment (max (LevelDecision.bound u) (LevelDecision.bound v)) μ) ≠
      v.eval (assignment (max (LevelDecision.bound u) (LevelDecision.bound v)) μ)
    rw [assignment_eval μ u (LevelDecision.wf_bound u (Nat.le_max_left _ _)),
      assignment_eval μ v (LevelDecision.wf_bound v (Nat.le_max_right _ _))]
    exact he

theorem equiv_iff_bounded (u v : VLevel) :
    u ≈ v ↔ ∀ ls : List Nat, ls.length = assignmentLength u v →
      (∀ k ∈ ls, k ≤ assignmentBound u v) → u.eval ls = v.eval ls := by
  constructor
  · intro h ls _ _; exact VLevel.equiv_def.mp h ls
  · intro h
    by_contra hn
    obtain ⟨ls, hl, hb, he⟩ := bounded_inequivalence u v hn
    exact he (h ls hl hb)

end VibeMath.Research.LevelSmallModel
