import Lean4Lean.Verify.Level

/-!
# An exact decision procedure for core universe-level equality

This uses Lean4Lean's canonical normalizer, with the two upstream tree-map
assumptions replaced by checked proofs in our recorded integration patch.
The faster `isEquiv'` entry point still has additional trust assumptions and is
deliberately not used. The result below concerns the actual semantic `VLevel`
equivalence quantified over all assignments, not a finite sample of levels.

An executable decision procedure with a correctness proof is one ingredient
of proof certificates. Mathlib-formal computability is a separate obligation.
-/

open Lean4Lean

namespace VibeMath.Research.LevelDecision

/-- Represent a universe parameter index by an anonymous-rooted numerical Lean name. -/
def parameterName (i : Nat) : Lean.Name := .num .anonymous i

/-- The ordered names of all universe parameters below the given bound. -/
def parameterNames (n : Nat) : List Lean.Name := (List.range n).map parameterName

theorem parameterName_injective : Function.Injective parameterName := by
  intro i j h
  cases h
  rfl

theorem parameter_index {i n : Nat} (h : i < n) :
    (parameterNames n).idxOf (parameterName i) = i := by
  have hn : (parameterNames n).Nodup :=
    List.Pairwise.map parameterName (fun _ _ hne heq => hne (parameterName_injective heq))
      List.nodup_range
  have hi : i < (parameterNames n).length := by simpa [parameterNames] using h
  simpa [parameterNames] using hn.idxOf_getElem i hi

/-- Translate core universe expressions into native levels using the injective numerical parameter
names. -/
def native : VLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (native u)
  | .max u v => .max (native u) (native v)
  | .imax u v => .imax (native u) (native v)
  | .param i => .param (parameterName i)

theorem roundtrip {n : Nat} (u : VLevel) (h : u.WF n) :
    VLevel.ofLevel (parameterNames n) (native u) = some u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [native, VLevel.ofLevel, ih h]
  | max u v ihu ihv | imax u v ihu ihv =>
    simp [native, VLevel.ofLevel, ihu h.1, ihv h.2]
  | param i =>
    simp only [native, VLevel.ofLevel, parameter_index h]
    have hi : i < (parameterNames n).length := by simpa [parameterNames, VLevel.WF] using h
    simp [hi]

/-- One past the greatest universe-parameter index occurring in an expression, or zero when none
occurs. -/
def bound : VLevel → Nat
  | .zero => 0
  | .succ u => bound u
  | .max u v | .imax u v => max (bound u) (bound v)
  | .param i => i + 1

theorem wf_bound (u : VLevel) {n : Nat} (h : bound u ≤ n) : u.WF n := by
  induction u with
  | zero => trivial
  | succ u ih => exact ih h
  | max u v ihu ihv | imax u v ihu ihv =>
    exact ⟨ihu (Nat.le_trans (Nat.le_max_left _ _) h),
      ihv (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | param i => exact h

/-- Compare canonical normal forms of the translated universe expressions. -/
def check (u v : VLevel) : Bool :=
  Lean.Level.Normalize.normalize (native u) == Lean.Level.Normalize.normalize (native v)

theorem check_iff (u v : VLevel) : check u v = true ↔ u ≈ v := by
  let n := max (bound u) (bound v)
  have hu : u.WF n := wf_bound u (Nat.le_max_left _ _)
  have hv : v.WF n := wf_bound v (Nat.le_max_right _ _)
  exact Lean.Level.Normalize.normalize_complete (roundtrip u hu) (roundtrip v hv)

/-- A decision procedure for semantic universe equality, justified by the normalization check's
proved equivalence. -/
def decideEquiv (u v : VLevel) : Decidable (u ≈ v) :=
  if h : check u v = true then .isTrue ((check_iff u v).mp h)
  else .isFalse (fun he => h ((check_iff u v).mpr he))

#print axioms check_iff
#print axioms decideEquiv

end VibeMath.Research.LevelDecision
