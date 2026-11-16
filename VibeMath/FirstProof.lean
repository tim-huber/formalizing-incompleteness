import Std

/-!
Our first experiment: an infinite directed graph on the natural numbers.
There are edges n → n + 2 and n → n + 4 at every vertex n.
Conjecture: every vertex reachable from 0 is even.

This lesson uses Lean's standard library only. It is a stepping stone toward
reading graph algorithms and invariants in CSLib / cslib-frontier, not a library
integration. The graph is represented implicitly by the path rules below.
-/

namespace VibeMath

/-- A proof of `Reachable n` records a finite directed path from 0 to `n`.
These are the only ways to construct such a proof. -/
inductive Reachable : Nat → Prop where
  | start : Reachable 0
  | addTwo {n : Nat} : Reachable n → Reachable (n + 2)
  | addFour {n : Nat} : Reachable n → Reachable (n + 4)

-- A concrete path: 0 → 2 → 6.
example : Reachable 6 :=
  Reachable.addFour (Reachable.addTwo Reachable.start)

/-- An invariant: the remainder on division by 2 is always zero. -/
theorem reachable_even (n : Nat) (h : Reachable n) : n % 2 = 0 := by
  -- Induction examines how the evidence of reachability was constructed.
  induction h with
  | start =>
    -- Starting state: 0 % 2 = 0, by computation.
    rfl
  | addTwo h ih =>
    -- `ih` says the previous state has remainder zero.
    -- `omega` checks the required natural-number arithmetic.
    omega
  | addFour h ih =>
    omega

/-- A consequence about *all* finite paths, not just tested paths. -/
theorem seven_unreachable : ¬ Reachable 7 := by
  intro h
  have invariant := reachable_even 7 h
  omega

-- Learning prompts (try answering in English before writing Lean):
-- 1. If we allow adding 3, which part of the invariant proof breaks?
-- 2. If we replace adding 4 with adding 6, does the proof idea still work?
-- 3. Is the converse true: is every even natural number reachable?
--    What would you induct on to prove it?

-- Audit the assumptions used by our main theorem.
#print axioms reachable_even

end VibeMath
