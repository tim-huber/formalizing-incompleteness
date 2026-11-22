import Lean4Lean.Theory.Typing.Lemmas

/-! Apply a typed function to a freshly bound variable without changing the
codomain syntax. This is the basic step for generated lambda telescopes. -/

open Lean4Lean

namespace VibeMath.Research.BinderTyping

/-- Under a fresh binder, applying the lifted function to variable zero has
exactly its original dependent codomain, by capture-free substitution. -/
theorem apply_fresh {env : VEnv} {U : Nat} {Γ : List VExpr} {f A B : VExpr}
    (henv : env.Ordered) (hf : env.HasType U Γ f (.forallE A B)) :
    env.HasType U (A :: Γ) (.app f.lift (.bvar 0)) B := by
  have shifted : env.HasType U (A :: Γ) f.lift (.forallE A.lift (B.liftN 1 1)) :=
    hf.weakN henv .one
  simpa only [VExpr.inst_liftN_bvar] using
    VEnv.HasType.app shifted (VEnv.HasType.bvar Lookup.zero)

end VibeMath.Research.BinderTyping
