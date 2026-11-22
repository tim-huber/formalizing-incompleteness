import Research.NatRecursorDefinitions

/-!
Core conversion lemmas and a tactic for semantic universe-level equality.
All results construct ordinary proofs without a typechecking oracle.
-/

open Lean4Lean

namespace VibeMath.Research.BetaTyping

theorem convert {env : VEnv} {U : Nat} {Γ : List VExpr} {e A B : VExpr} {u : VLevel}
    (ht : env.HasType U Γ e A) (he : env.IsDefEq U Γ A B (.sort u)) :
    env.HasType U Γ e B := .defeqDF he ht

theorem convert_eq {env : VEnv} {U : Nat} {Γ : List VExpr} {e e' A B : VExpr} {u : VLevel}
    (ht : env.IsDefEq U Γ e e' A) (he : env.IsDefEq U Γ A B (.sort u)) :
    env.IsDefEq U Γ e e' B := .defeqDF he ht

theorem reflexivity {env : VEnv} {U : Nat} {Γ : List VExpr} {e A : VExpr}
    (ht : env.HasType U Γ e A) : env.IsDefEq U Γ e e A := ht

theorem beta_left {env : VEnv} {U : Nat} {Γ : List VExpr} {A b B a c : VExpr}
    (hb : env.HasType U (A :: Γ) b B) (ha : env.HasType U Γ a A)
    (hc : env.IsDefEq U Γ (b.inst a) c (B.inst a)) :
    env.IsDefEq U Γ (.app (.lam A b) a) c (B.inst a) := (VEnv.IsDefEq.beta hb ha).trans hc

theorem beta_right {env : VEnv} {U : Nat} {Γ : List VExpr} {A b B a c : VExpr}
    (hb : env.HasType U (A :: Γ) b B) (ha : env.HasType U Γ a A)
    (hc : env.IsDefEq U Γ c (b.inst a) (B.inst a)) :
    env.IsDefEq U Γ c (.app (.lam A b) a) (B.inst a) := hc.trans (VEnv.IsDefEq.beta hb ha).symm

theorem type_at_beta {env : VEnv} {U : Nat} {Γ : List VExpr} {A b a e : VExpr} {u : VLevel}
    (hb : env.HasType U (A :: Γ) b (.sort u)) (ha : env.HasType U Γ a A)
    (he : env.HasType U Γ e (b.inst a)) :
    env.HasType U Γ e (.app (.lam A b) a) := .defeqDF (VEnv.IsDefEq.beta hb ha).symm he

/-- Apply an equality of lambdas and check both beta contractions explicitly. -/
theorem apply_lambdas {env : VEnv} {U : Nat} {Γ : List VExpr} {A B b c a : VExpr}
    (h : env.IsDefEq U Γ (.lam A b) (.lam A c) (.forallE A B))
    (hb : env.HasType U (A :: Γ) b B) (hc : env.HasType U (A :: Γ) c B)
    (ha : env.HasType U Γ a A) :
    env.IsDefEq U Γ (b.inst a) (c.inst a) (B.inst a) :=
  (VEnv.IsDefEq.beta hb ha).symm.trans ((VEnv.IsDefEq.appDF h ha).trans (VEnv.IsDefEq.beta hc ha))

/-- Apply a defining equality and contract the resulting lambda on its right. -/
theorem apply_lambda_right {env : VEnv} {U : Nat} {Γ : List VExpr} {A B f b a : VExpr}
    (h : env.IsDefEq U Γ f (.lam A b) (.forallE A B))
    (hb : env.HasType U (A :: Γ) b B) (ha : env.HasType U Γ a A) :
    env.IsDefEq U Γ (.app f a) (b.inst a) (B.inst a) :=
  (VEnv.IsDefEq.appDF h ha).trans (VEnv.IsDefEq.beta hb ha)

theorem forall_prop {env : VEnv} {U : Nat} {Γ : List VExpr} {A B : VExpr} {u : VLevel}
    (hu : u.WF U) (hA : env.HasType U Γ A (.sort u))
    (hB : env.HasType U (A :: Γ) B (.sort .zero)) :
    env.HasType U Γ (.forallE A B) (.sort .zero) := by
  have levels : env.IsDefEq U Γ (.sort (.imax u .zero)) (.sort .zero)
      (.sort (.succ (.imax u .zero))) :=
    .sortDF ⟨hu, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels (.forallEDF hA hB)

/-- Congruence for propositions quantified over definitionally equal domains. -/
theorem forall_prop_eq {env : VEnv} {U : Nat} {Γ : List VExpr} {A A' B B' : VExpr} {u : VLevel}
    (hu : u.WF U) (hA : env.IsDefEq U Γ A A' (.sort u))
    (hB : env.IsDefEq U (A :: Γ) B B' (.sort .zero)) :
    env.IsDefEq U Γ (.forallE A B) (.forallE A' B') (.sort .zero) := by
  have levels : env.IsDefEq U Γ (.sort (.imax u .zero)) (.sort .zero)
      (.sort (.succ (.imax u .zero))) :=
    .sortDF ⟨hu, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels (.forallEDF hA hB)

/-- Reduce core universe equivalence to pointwise natural-number arithmetic. -/
syntax (name := coreLevel) "core_level" : tactic

macro_rules
  | `(tactic| core_level) => `(tactic|
      (apply VLevel.equiv_def.mpr; intro ls; simp only [VLevel.eval, Lean.Nat.imax, Nat.max_self] <;> omega))

end VibeMath.Research.BetaTyping
