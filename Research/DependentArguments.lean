import Research.DependentTelescope

/-! Typed argument lists for arbitrary dependent index telescopes.
Argument expressions live in one ambient context. Supplying an argument
substitutes it throughout the remaining dependent domains and final codomain.
This supplies uniform family, motive, and recursor instantiation for indexed types.
-/

open Lean4Lean

namespace VibeMath.Research.DependentArguments

open DependentTelescope

/-- Apply arguments in their declaration order. -/
def apply : VExpr → List VExpr → VExpr
  | f, [] => f
  | f, a :: rest => apply (.app f a) rest

/-- Remove the oldest binder first; the remaining binders determine its index. -/
def instantiate : List VExpr → VExpr → VExpr
  | [], B => B
  | a :: rest, B => instantiate rest (B.inst a rest.length)

/-- A dependent argument sequence checks each expression at the domain obtained
after substituting all earlier arguments. No equal-domain or universe restriction is used. -/
inductive Typed (env : VEnv) (U : Nat) (Γ : List VExpr) : List VExpr → List VExpr → Prop where
  | nil : Typed env U Γ [] []
  | cons {A a : VExpr} {domains args : List VExpr} :
    env.HasType U Γ a A → Typed env U Γ (DependentTelescope.instantiate a 0 domains) args →
    Typed env U Γ (A :: domains) (a :: args)

theorem Typed.length {env : VEnv} {U : Nat} {Γ domains args : List VExpr}
    (h : Typed env U Γ domains args) : domains.length = args.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa [DependentTelescope.instantiate_length] using congrArg Nat.succ ih

/-- The ordinary application rule extends to the full dependent argument sequence. -/
theorem Typed.apply {env : VEnv} {U : Nat} {Γ domains args : List VExpr} {f B : VExpr}
    (h : Typed env U Γ domains args) (hf : env.HasType U Γ f (foralls domains B)) :
    env.HasType U Γ (apply f args) (instantiate args B) := by
  induction h generalizing f B with
  | nil => exact hf
  | @cons A a domains args ha ht ih =>
    have applied := VEnv.HasType.app hf ha
    rw [DependentTelescope.foralls_instantiate] at applied
    have hlen : domains.length = args.length := by
      simpa only [DependentTelescope.instantiate_length] using ht.length
    simpa only [DependentArguments.apply, instantiate, Nat.zero_add, hlen] using ih applied

theorem instantiate_sort (args : List VExpr) (u : VLevel) :
    instantiate args (.sort u) = .sort u := by
  induction args <;> simp only [instantiate, VExpr.inst, *]

/-- Substitution outside the freshly bound arguments commutes with their applications. -/
theorem applyFresh_instantiate (domains : List VExpr) (f a : VExpr) (k : Nat) :
    (applyFresh domains f).inst a (k + domains.length) = applyFresh domains (f.inst a k) := by
  induction domains generalizing f k with
  | nil => simp only [applyFresh, List.length_nil, Nat.add_zero]
  | cons A domains ih =>
    have hindex : k + (A :: domains).length = (k + 1) + domains.length := by simp; omega
    rw [hindex, applyFresh, ih]
    simp only [VExpr.inst, ← VExpr.lift_instN_lo, VExpr.instVar, applyFresh]
    simp

/-- Instantiating all newly bound variables reproduces the supplied argument applications. -/
theorem instantiate_applyFresh (domains args : List VExpr) (f : VExpr)
    (hlen : domains.length = args.length) :
    instantiate args (applyFresh domains f) = apply f args := by
  induction args generalizing domains f with
  | nil => cases domains with
    | nil => rfl
    | cons A rest => simp at hlen
  | cons a args ih =>
    cases domains with
    | nil => simp at hlen
    | cons A domains =>
      have ht : domains.length = args.length := Nat.succ.inj hlen
      simp only [instantiate, applyFresh, apply]
      rw [← ht, show domains.length = 0 + domains.length by omega,
        applyFresh_instantiate]
      simpa only [VExpr.inst, VExpr.inst_lift, VExpr.instVar_zero] using
        ih domains (.app f a) ht

/-- A motive or a recursor acts dependently on a major premise of type `T`. -/
def fiberArrow (T m : VExpr) : VExpr := .forallE T (.app m.lift (.bvar 0))

theorem fiberArrow_instantiate (T m a : VExpr) (k : Nat) :
    (fiberArrow T m).inst a k = fiberArrow (T.inst a k) (m.inst a k) := by
  simp [fiberArrow, VExpr.inst, ← VExpr.lift_instN_lo, VExpr.instVar]

theorem instantiate_fiberArrow (args : List VExpr) (T m : VExpr) :
    instantiate args (fiberArrow T m) = fiberArrow (instantiate args T) (instantiate args m) := by
  induction args generalizing T m <;> simp only [instantiate, fiberArrow_instantiate, *]

theorem instantiate_forall_sort (args : List VExpr) (T : VExpr) (v : VLevel) :
    instantiate args (.forallE T (.sort v)) = .forallE (instantiate args T) (.sort v) := by
  induction args generalizing T <;> simp only [instantiate, VExpr.inst, *]

/-- The motive header quantifies all indices before the indexed major premise. -/
def motiveType (domains : List VExpr) (family : VExpr) (v : VLevel) : VExpr :=
  foralls domains (.forallE (applyFresh domains family) (.sort v))

/-- After parameters, motives, and minors, a recursor quantifies the same dependent indices. -/
def recursorType (domains : List VExpr) (family motive : VExpr) : VExpr :=
  foralls domains (fiberArrow (applyFresh domains family) (applyFresh domains motive))

variable {env : VEnv} {U : Nat} {Γ domains args : List VExpr} {family motive rec : VExpr}
  {u v : VLevel}

/-- Apply a family to any well-typed dependent index list. -/
theorem family_at (hargs : Typed env U Γ domains args)
    (hf : env.HasType U Γ family (foralls domains (.sort u))) :
    env.HasType U Γ (apply family args) (.sort u) := by
  simpa only [instantiate_sort] using hargs.apply hf

/-- A generated motive is typed at the exact same indexed family application. -/
theorem motive_at (hargs : Typed env U Γ domains args)
    (hm : env.HasType U Γ motive (motiveType domains family v)) :
    env.HasType U Γ (apply motive args) (.forallE (apply family args) (.sort v)) := by
  simpa only [motiveType, instantiate_forall_sort,
    instantiate_applyFresh domains args family hargs.length] using hargs.apply hm

/-- Instantiating a generated recursor preserves its dependent result at the chosen indices. -/
theorem recursor_at (hargs : Typed env U Γ domains args)
    (hr : env.HasType U Γ rec (recursorType domains family motive)) :
    env.HasType U Γ (apply rec args) (fiberArrow (apply family args) (apply motive args)) := by
  simpa only [recursorType, instantiate_fiberArrow,
    instantiate_applyFresh domains args family hargs.length,
    instantiate_applyFresh domains args motive hargs.length] using hargs.apply hr

/-- The final major-premise application has the exact motive at that indexed value. -/
theorem fiber_apply {T m f t : VExpr}
    (hf : env.HasType U Γ f (fiberArrow T m)) (ht : env.HasType U Γ t T) :
    env.HasType U Γ (.app f t) (.app m t) := by
  simpa only [fiberArrow, VExpr.inst, VExpr.inst_lift, VExpr.instVar_zero] using
    VEnv.HasType.app hf ht

end VibeMath.Research.DependentArguments
