import Research.ExtensionalityPrelude

/-! Derive quotient computation from the stored primitive equation and the
checked Quot.liftOn body. These are typed reductions, not new assumptions. -/

open Lean4Lean

namespace VibeMath.Research.QuotientReduction

open BetaTyping

/-- The core type of proposition-valued binary relations on `α`. -/
def relationType (α : VExpr) : VExpr := .forallE α (.forallE α.lift (.sort .zero))
/-- The nondependent function type from `α` to `β`, with the codomain lifted under its binder. -/
def functionType (α β : VExpr) : VExpr := .forallE α β.lift
/-- The proposition that related inputs have equal images under `f`, at output universe `v`. -/
def respects (v : VLevel) (α r β f : VExpr) : VExpr :=
  .forallE α (.forallE α.lift
    (.forallE (.app (.app (r.liftN 2) (.bvar 1)) (.bvar 0))
      (EqualityRules.eqApp v (β.liftN 3)
        (.app (f.liftN 3) (.bvar 2)) (.app (f.liftN 3) (.bvar 1)))))

/-- A binary relation on the domain in the preceding binder. -/
def relationBinder : VExpr := relationType (.bvar 0)
/-- A representative-level function from the quotient's domain to the selected codomain. -/
def functionBinder : VExpr := functionType (.bvar 2) (.bvar 0)
/-- The relation-respect obligation for the function in the preceding binder. -/
def respectBinder : VExpr := respects (.param 1) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
/-- Newest-first context containing a representative, respect proof, function, codomain, relation,
and domain. -/
def context : List VExpr :=
  [.bvar 4, respectBinder, functionBinder, .sort (.param 1), relationBinder, .sort (.param 0)]

/-- Apply the quotient type former to its domain and relation at universe `u`. -/
def quotient (u : VLevel) (α r : VExpr) : VExpr := .app (.app (.const ``Quot [u]) α) r
/-- Inject a representative into the quotient at the specified universe. -/
def mk (u : VLevel) (α r a : VExpr) : VExpr := .app (.app (.app (.const ``Quot.mk [u]) α) r) a
/-- Apply primitive quotient elimination to the representative function, respect proof, and quotient
value. -/
def lift (u v : VLevel) (α r β f c q : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.app (.const ``Quot.lift [u, v]) α) r) β) f) c) q
/-- Apply the derived quotient eliminator with the quotient value preceding the function and respect
proof. -/
def liftOn (u v : VLevel) (α r β f c q : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.app (.const ``Quot.liftOn [u, v]) α) β) r) q) f) c

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst)
    (mkLookup : env.constants ``Quot.mk = some quotMkConst)
    (liftLookup : env.constants ``Quot.lift = some quotLiftConst)

include eqLookup mkLookup liftLookup in
theorem lift_open (equation : env.defeqs quotDefEq) :
    env.IsDefEq 2 context
      (lift (.param 0) (.param 1) (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1)
        (mk (.param 0) (.bvar 5) (.bvar 4) (.bvar 0)))
      (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  have h : env.IsDefEq 2 context quotDefEq.lhs quotDefEq.rhs quotDefEq.type :=
    .extra equation (ls := [.param 0, .param 1]) (by decide) rfl
  have hα := apply_lambdas (a := .bvar 5) h (by type_tac) (by type_tac) (by type_tac)
  have hr := apply_lambdas (a := .bvar 4) hα (by type_tac) (by type_tac) (by type_tac)
  have hβ := apply_lambdas (a := .bvar 3) hr (by type_tac) (by type_tac) (by type_tac)
  have hf := apply_lambdas (a := .bvar 2) hβ (by type_tac) (by type_tac) (by type_tac)
  have hc := apply_lambdas (a := .bvar 1) hf (by type_tac) (by type_tac) (by type_tac)
  exact apply_lambdas (a := .bvar 0) hc (by type_tac) (by type_tac) (by type_tac)

include eqLookup quotLookup mkLookup liftLookup in
theorem liftOn_open (equation : env.defeqs quotDefEq)
    (definition : env.defeqs ExtensionalityPrelude.liftOn.toDefEq) :
    env.IsDefEq 2 context
      (liftOn (.param 0) (.param 1) (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1)
        (mk (.param 0) (.bvar 5) (.bvar 4) (.bvar 0)))
      (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  have h : env.IsDefEq 2 context (.const ``Quot.liftOn [.param 0, .param 1])
      ExtensionalityPrelude.liftOn.value ExtensionalityPrelude.liftOn.type :=
    .extra definition (ls := [.param 0, .param 1]) (by decide) rfl
  have hα := apply_lambda_right (a := .bvar 5) h (by type_tac) (by type_tac)
  have hβ := apply_lambda_right (a := .bvar 3) hα (by type_tac) (by type_tac)
  have hr := apply_lambda_right (a := .bvar 4) hβ (by type_tac) (by type_tac)
  have hq := apply_lambda_right (a := mk (.param 0) (.bvar 5) (.bvar 4) (.bvar 0)) hr
    (by type_tac) (by type_tac)
  have hf := apply_lambda_right (a := .bvar 2) hq (by type_tac) (by type_tac)
  have hc := apply_lambda_right (a := .bvar 1) hf (by type_tac) (by type_tac)
  exact hc.trans (lift_open eqLookup mkLookup liftLookup equation)

/-- Substitute domain, relation, codomain, function, respect proof, and representative into the
six-variable reduction context. -/
def arguments (α r β f c a : VExpr) : VExpr.Subst :=
  (((((VExpr.Subst.id.cons α).cons r).cons β).cons f).cons c).cons a

include eqLookup in
private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u v : VLevel}
    {α r β f c a : VExpr} (hu : u.WF U) (hv : v.WF U)
    (hα : env.HasType U Γ α (.sort u))
    (hr : env.HasType U Γ r (relationType α))
    (hβ : env.HasType U Γ β (.sort v))
    (hf : env.HasType U Γ f (functionType α β))
    (hc : env.HasType U Γ c (respects v α r β f))
    (ha : env.HasType U Γ a α) :
    VEnv.Ctx.SubstEq env U Γ (arguments α r β f c a) (arguments α r β f c a)
      (context.map (VExpr.instL [u, v])) := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have sourceα : env.IsType 2 [] (.sort (.param 0)) := ⟨_, by type_tac⟩
  have sourceR : env.IsType 2 [.sort (.param 0)] relationBinder := ⟨_, by type_tac⟩
  have sourceβ : env.IsType 2 [relationBinder, .sort (.param 0)] (.sort (.param 1)) := ⟨_, by type_tac⟩
  have sourceF : env.IsType 2 [.sort (.param 1), relationBinder, .sort (.param 0)] functionBinder :=
    ⟨_, by type_tac⟩
  have sourceC : env.IsType 2 [functionBinder, .sort (.param 1), relationBinder, .sort (.param 0)]
      respectBinder := ⟨_, by type_tac⟩
  have sourceA : env.IsType 2 [respectBinder, functionBinder, .sort (.param 1), relationBinder, .sort (.param 0)]
      (.bvar 4) := ⟨_, by type_tac⟩
  obtain ⟨_, sourceα⟩ := sourceα
  obtain ⟨_, sourceR⟩ := sourceR
  obtain ⟨_, sourceβ⟩ := sourceβ
  obtain ⟨_, sourceF⟩ := sourceF
  obtain ⟨_, sourceC⟩ := sourceC
  obtain ⟨_, sourceA⟩ := sourceA
  refine .cons (.cons (.cons (.cons (.cons (.cons .nil
    (sourceα.instL levels) ?_) (sourceR.instL levels) ?_) (sourceβ.instL levels) ?_)
      (sourceF.instL levels) ?_) (sourceC.instL levels) ?_) (sourceA.instL levels) ?_
  · simpa [VEnv.HasType, context, arguments, relationBinder, functionBinder, respectBinder,
      relationType, functionType, respects, EqualityRules.eqApp, VExpr.instL, VLevel.inst,
      VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using hα
  · simpa [VEnv.HasType, context, arguments, relationBinder, functionBinder, respectBinder,
      relationType, functionType, respects, EqualityRules.eqApp, VExpr.instL, VLevel.inst,
      VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using hr
  · simpa [VEnv.HasType, context, arguments, relationBinder, functionBinder, respectBinder,
      relationType, functionType, respects, EqualityRules.eqApp, VExpr.instL, VLevel.inst,
      VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using hβ
  · simpa [VEnv.HasType, context, arguments, relationBinder, functionBinder, respectBinder,
      relationType, functionType, respects, EqualityRules.eqApp, VExpr.instL, VLevel.inst,
      VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using hf
  · simpa [VEnv.HasType, context, arguments, relationBinder, functionBinder, respectBinder,
      relationType, functionType, respects, EqualityRules.eqApp, VExpr.instL, VLevel.inst,
      VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using hc
  · simpa [VEnv.HasType, context, arguments, relationBinder, functionBinder, respectBinder,
      relationType, functionType, respects, EqualityRules.eqApp, VExpr.instL, VLevel.inst,
      VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using ha

include eqLookup mkLookup liftLookup in
theorem lift_rule {U : Nat} {Γ : List VExpr} {u v : VLevel} {α r β f c a : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs quotDefEq)
    (hu : u.WF U) (hv : v.WF U)
    (hα : env.HasType U Γ α (.sort u))
    (hr : env.HasType U Γ r (relationType α))
    (hβ : env.HasType U Γ β (.sort v))
    (hf : env.HasType U Γ f (functionType α β))
    (hc : env.HasType U Γ c (respects v α r β f))
    (ha : env.HasType U Γ a α) :
    env.IsDefEq U Γ (lift u v α r β f c (mk u α r a)) (.app f a) β := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have source := (lift_open eqLookup mkLookup liftLookup equation).instL levels
  have result := source.subst ordered (arguments_typed eqLookup hu hv hα hr hβ hf hc ha) contextWF
  simpa [lift, liftOn, mk, VExpr.instL, VLevel.inst, VExpr.subst, arguments, VExpr.Subst.cons] using result

include eqLookup quotLookup mkLookup liftLookup in
theorem liftOn_rule {U : Nat} {Γ : List VExpr} {u v : VLevel} {α r β f c a : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs quotDefEq)
    (definition : env.defeqs ExtensionalityPrelude.liftOn.toDefEq)
    (hu : u.WF U) (hv : v.WF U)
    (hα : env.HasType U Γ α (.sort u))
    (hr : env.HasType U Γ r (relationType α))
    (hβ : env.HasType U Γ β (.sort v))
    (hf : env.HasType U Γ f (functionType α β))
    (hc : env.HasType U Γ c (respects v α r β f))
    (ha : env.HasType U Γ a α) :
    env.IsDefEq U Γ (liftOn u v α r β f c (mk u α r a)) (.app f a) β := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simp_all
  have source := (liftOn_open eqLookup quotLookup mkLookup liftLookup equation definition).instL levels
  have result := source.subst ordered (arguments_typed eqLookup hu hv hα hr hβ hf hc ha) contextWF
  simpa [lift, liftOn, mk, VExpr.instL, VLevel.inst, VExpr.subst, arguments, VExpr.Subst.cons] using result

end VibeMath.Research.QuotientReduction
