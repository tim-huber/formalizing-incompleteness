module

public import Mathlib.Logic.Equiv.Fintype

/-! Finite partial bijections extend to permutations. This module-system boundary
lets the legacy Lean4Lean-based modules reuse Mathlib's extension theorem. -/

public section

namespace VibeMath.Research.FinitePermutation

/-- Two injections of the same finite domain are related by a permutation of
their codomain. This reuses Mathlib's finite-subtype extension construction. -/
theorem extend {α β : Type*} [Finite α] (f g : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm β, ∀ a, σ (f a) = g a :=
  Equiv.Perm.exists_extending_pair f g hf hg

end VibeMath.Research.FinitePermutation
