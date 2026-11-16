import Research.LogicalInterface
import Research.EqualityRules

/-! The additional equality and induction constants needed to derive arithmetic
strength from the finite PA-minus base. Each lookup remains explicit. -/

open Lean4Lean

namespace VibeMath.Research

/-- The logical interface plus exact headers for equality elimination, reflexivity, addition by one,
and natural-number induction. -/
structure ArithmeticInterface (env : VEnv) : Prop extends LogicalInterface env where
  eqRec : env.constants ``Eq.ndrec = some ⟨2, EqualityRules.eqNdrecType⟩
  eqRefl : env.constants ``Eq.refl = some ⟨1, EqualityRules.eqReflType⟩
  addOne : env.constants ``Nat.add_one = some ⟨0, EqualityRules.addOneType⟩
  recursor : env.constants ``Nat.rec = some ⟨1, Induction.natRecType⟩

end VibeMath.Research
