import Std

/-!
An exact description of the vertices reachable from 0 using +4 and +6.

Proof plan:
* Forward: induct on the path. Every edge preserves evenness and lands above 2.
* Backward: use strong induction on the destination n. Handle 0 and 6 directly;
  otherwise, reach n - 4 using the induction hypothesis, then take a +4 edge.
  The special case 6 avoids asking for a path to the unreachable vertex 2.
-/

namespace VibeMath.FourSix

/-- Evidence of a finite path from 0, with edges +4 and +6. -/
inductive Reachable : Nat → Prop where
  | start : Reachable 0
  | addFour {n : Nat} : Reachable n → Reachable (n + 4)
  | addSix {n : Nat} : Reachable n → Reachable (n + 6)

/-- Direction 1: a path implies evenness and exclusion of 2. -/
theorem reachable_condition {n : Nat} (h : Reachable n) :
    n % 2 = 0 ∧ n ≠ 2 := by
  induction h with
  | start =>
    constructor
    · rfl
    · omega
  | addFour h ih =>
    obtain ⟨heven, _⟩ := ih
    constructor
    · omega
    · omega
  | addSix h ih =>
    obtain ⟨heven, _⟩ := ih
    constructor
    · omega
    · omega

/-- Direction 2: every even natural number other than 2 has a path. -/
theorem reachable_of_condition (n : Nat) :
    n % 2 = 0 → n ≠ 2 → Reachable n := by
  -- `ih` will let us use the theorem for any strictly smaller destination.
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro heven hnotTwo
    by_cases hzero : n = 0
    · subst n
      exact Reachable.start
    by_cases hsix : n = 6
    · subst n
      exact Reachable.addSix Reachable.start
    -- Outside the two base cases, subtracting 4 preserves our condition.
    have hlarge : 4 ≤ n := by omega
    have hsmaller : n - 4 < n := by omega
    have hprevEven : (n - 4) % 2 = 0 := by omega
    have hprevNotTwo : n - 4 ≠ 2 := by omega
    -- The induction hypothesis supplies an actual proof of reachability.
    have previous : Reachable (n - 4) :=
      ih (n - 4) hsmaller hprevEven hprevNotTwo
    have next : Reachable (n - 4 + 4) := Reachable.addFour previous
    have hrestore : n - 4 + 4 = n := by omega
    simpa only [hrestore] using next

/-- The exact characterization. `↔` means "if and only if". -/
theorem reachable_iff (n : Nat) :
    Reachable n ↔ (n % 2 = 0 ∧ n ≠ 2) := by
  constructor
  · intro path
    exact reachable_condition path
  · intro condition
    obtain ⟨heven, hnotTwo⟩ := condition
    exact reachable_of_condition n heven hnotTwo

-- The mixed path that distinguishes reachability from the union of multiples.
example : Reachable 10 := Reachable.addSix (Reachable.addFour Reachable.start)

-- We can now apply the characterization instead of building a path by hand.
example : Reachable 100 := (reachable_iff 100).mpr (by omega)
example : ¬ Reachable 2 := by
  intro path
  have condition := (reachable_iff 2).mp path
  omega

-- No `sorry` or additional axioms are used in these proofs.
#print axioms reachable_iff

end VibeMath.FourSix
