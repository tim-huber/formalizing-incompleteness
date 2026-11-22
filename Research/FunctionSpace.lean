import Research.QuotientReduction

/-! Typed dependent function spaces and their pointwise equality relation,
including the beta conversions needed by the quotient proof of funext. -/

open Lean4Lean

namespace VibeMath.Research.FunctionSpace

open BetaTyping

/-- The dependent function type `(a : α) → β a`, with the family lifted beneath the binder. -/
def function (α β : VExpr) : VExpr := .forallE α (.app β.lift (.bvar 0))
/-- The proposition that `f a = g a` for every `a : α`, at the codomain universe `v`. -/
def pointwise (v : VLevel) (α β f g : VExpr) : VExpr :=
  .forallE α (EqualityRules.eqApp v (.app β.lift (.bvar 0))
    (.app f.lift (.bvar 0)) (.app g.lift (.bvar 0)))
/-- Abstract two dependent functions in the pointwise-equality proposition. -/
def relation (v : VLevel) (α β : VExpr) : VExpr :=
  .lam (function α β) (.lam (function α β).lift
    (pointwise v (α.liftN 2) (β.liftN 2) (.bvar 1) (.bvar 0)))

/-- A family over the preceding domain, taking values in universe parameter one. -/
def familyBinder : VExpr := .forallE (.bvar 0) (.sort (.param 1))
/-- Newest-first context containing the codomain family and its domain in universe parameter zero. -/
def context : List VExpr := [familyBinder, .sort (.param 0)]
/-- Extend the domain/family context by two dependent functions. -/
def pairContext : List VExpr := function (.bvar 2) (.bvar 1) :: function (.bvar 1) (.bvar 0) :: context

variable {env : VEnv} (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)

theorem function_source : env.HasType 2 context (function (.bvar 1) (.bvar 0))
    (.sort (.imax (.param 0) (.param 1))) :=
  VEnv.HasType.forallE (by type_tac) (by type_tac)

include eqLookup in
theorem relation_source : env.HasType 2 context (relation (.param 1) (.bvar 1) (.bvar 0))
    (QuotientReduction.relationType (function (.bvar 1) (.bvar 0))) := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
  exact forall_prop (u := .param 0) (by decide) (by type_tac) (by type_tac)

include eqLookup in
theorem relation_open : env.IsDefEq 2 pairContext
    (.app (.app (relation (.param 1) (.bvar 3) (.bvar 2)) (.bvar 1)) (.bvar 0))
    (pointwise (.param 1) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (.sort .zero) := by
  have first : env.IsDefEq 2 pairContext
      (.app (relation (.param 1) (.bvar 3) (.bvar 2)) (.bvar 1))
      (.lam (function (.bvar 3) (.bvar 2))
        (pointwise (.param 1) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 0)))
      (.forallE (function (.bvar 3) (.bvar 2)) (.sort .zero)) := by
    refine VEnv.IsDefEq.beta
      (B := .forallE (function (.bvar 4) (.bvar 3)) (.sort .zero)) ?_ (by type_tac)
    refine VEnv.HasType.lam (by type_tac) ?_
    exact forall_prop (u := .param 0) (by decide) (by type_tac) (by type_tac)
  refine (VEnv.IsDefEq.appDF first (by type_tac)).trans ?_
  refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ (by type_tac)
  exact forall_prop (u := .param 0) (by decide) (by type_tac) (by type_tac)

/-- Simultaneously substitute the domain and family for the two-variable function-space context,
with the family at index zero. -/
def arguments (α β : VExpr) : VExpr.Subst := (VExpr.Subst.id.cons α).cons β

private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {α β : VExpr}
    (hu : u.WF U) (hv : v.WF U) (hα : env.HasType U Γ α (.sort u))
    (hβ : env.HasType U Γ β (.forallE α (.sort v))) :
    VEnv.Ctx.SubstEq env U Γ (arguments α β) (arguments α β)
      (context.map (VExpr.instL [u, v])) := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have hαType : env.IsType 2 [] (.sort (.param 0)) := ⟨_, by type_tac⟩
  have hβType : env.IsType 2 [.sort (.param 0)] familyBinder := ⟨_, by type_tac⟩
  obtain ⟨_, hαType⟩ := hαType
  obtain ⟨_, hβType⟩ := hβType
  refine .cons (.cons .nil (hαType.instL levels) hα) (hβType.instL levels) ?_
  simpa [VEnv.HasType, arguments, familyBinder, VExpr.instL, VLevel.inst, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift] using hβ

theorem function_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {α β : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (hu : u.WF U) (hv : v.WF U) (hα : env.HasType U Γ α (.sort u))
    (hβ : env.HasType U Γ β (.forallE α (.sort v))) :
    env.HasType U Γ (function α β) (.sort (.imax u v)) := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have out := (function_source (env := env)).instL levels |>.subst ordered
    (arguments_typed hu hv hα hβ) contextWF
  simpa [function, VExpr.instL, VLevel.inst, VExpr.subst, arguments, VExpr.Subst.cons,
    VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.liftN, liftVar] using out

include eqLookup in
theorem relation_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {α β : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (hu : u.WF U) (hv : v.WF U) (hα : env.HasType U Γ α (.sort u))
    (hβ : env.HasType U Γ β (.forallE α (.sort v))) :
    env.HasType U Γ (relation v α β) (QuotientReduction.relationType (function α β)) := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have out := (relation_source eqLookup).instL levels |>.subst ordered
    (arguments_typed hu hv hα hβ) contextWF
  simpa [function, pointwise, relation, EqualityRules.eqApp, QuotientReduction.relationType,
    VExpr.instL, VLevel.inst, VExpr.subst, arguments, VExpr.Subst.cons, VExpr.Subst.lift,
    ← VExpr.lift_eq_lift', VExpr.liftN, liftVar, VExpr.liftN_liftN, VExpr.liftN'_liftN_lo, VExpr.lift] using out

include eqLookup in
theorem relation_rule {U : Nat} {Γ : List VExpr} {u v : VLevel} {α β f g : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (hu : u.WF U) (hv : v.WF U) (hα : env.HasType U Γ α (.sort u))
    (hβ : env.HasType U Γ β (.forallE α (.sort v)))
    (hf : env.HasType U Γ f (function α β)) (hg : env.HasType U Γ g (function α β)) :
    env.IsDefEq U Γ (.app (.app (relation v α β) f) g) (pointwise v α β f g) (.sort .zero) := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have sourceF : env.IsType 2 context (function (.bvar 1) (.bvar 0)) := ⟨_, function_source⟩
  have sourceG : env.IsType 2 (function (.bvar 1) (.bvar 0) :: context)
      (function (.bvar 2) (.bvar 1)) := ⟨_, by type_tac⟩
  obtain ⟨_, sourceF⟩ := sourceF
  obtain ⟨_, sourceG⟩ := sourceG
  let σ := ((arguments α β).cons f).cons g
  have args : VEnv.Ctx.SubstEq env U Γ σ σ (pairContext.map (VExpr.instL [u, v])) := by
    refine .cons (.cons (arguments_typed hu hv hα hβ) (sourceF.instL levels) ?_) (sourceG.instL levels) ?_
    · simpa [VEnv.HasType, σ, arguments, function, VExpr.instL, VLevel.inst, VExpr.subst,
        VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.liftN, liftVar] using hf
    · simpa [VEnv.HasType, σ, arguments, function, VExpr.instL, VLevel.inst, VExpr.subst,
        VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.liftN, liftVar] using hg
  have out := (relation_open eqLookup).instL levels |>.subst ordered args contextWF
  simpa [σ, arguments, relation, pointwise, function, EqualityRules.eqApp,
    VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
    ← VExpr.lift_eq_lift', VExpr.liftN, liftVar, VExpr.liftN_liftN, VExpr.liftN'_liftN_lo, VExpr.lift] using out

include eqLookup in
theorem equality_congr {U : Nat} {Γ : List VExpr} {u : VLevel} {α a a' b b' : VExpr}
    (hu : u.WF U) (hα : env.HasType U Γ α (.sort u))
    (ha : env.IsDefEq U Γ a a' α) (hb : env.IsDefEq U Γ b b' α) :
    env.IsDefEq U Γ (EqualityRules.eqApp u α a b) (EqualityRules.eqApp u α a' b') (.sort .zero) := by
  have hc : env.HasType U Γ (.const ``Eq [u]) (LogicalAdmission.eqConstant.type.instL [u]) :=
    VEnv.HasType.const eqLookup (by simpa using hu) rfl
  have hαEq : env.HasType U Γ (.app (.const ``Eq [u]) α)
      (.forallE α (.forallE α.lift (.sort .zero))) := by
    simpa [VEnv.HasType, LogicalAdmission.eqConstant, VExpr.instL, VLevel.inst,
      VExpr.inst, VExpr.instVar] using VEnv.HasType.app hc hα
  have hleft : env.IsDefEq U Γ (.app (.app (.const ``Eq [u]) α) a)
      (.app (.app (.const ``Eq [u]) α) a') (.forallE α (.sort .zero)) := by
    simpa [VExpr.inst, VExpr.inst_liftN_lo, VExpr.lift, VExpr.inst_lift] using
      VEnv.IsDefEq.appDF hαEq ha
  simpa [EqualityRules.eqApp, VExpr.inst] using VEnv.IsDefEq.appDF hleft hb

end VibeMath.Research.FunctionSpace
