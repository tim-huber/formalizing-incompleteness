import Research.ProductDefinitions
import Research.ProductProjectionTyping
import Research.BetaTypeTactic

/-! The native product first projection computes on an explicit constructor.
The computation is derived from admitted definitions and the recursor equation. -/

open Lean4Lean

namespace VibeMath.Research.ProductReduction

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

open ProductAdmission ProductDefinitions BetaTyping

/-- Newest-first context containing the second value, first value, second type, and first type. -/
def context : List VExpr := [.bvar 1, .bvar 1, .sort (.param 1), .sort (.param 0)]
/-- Build the pair from the two values in the reduction context. -/
def constructor : VExpr := .app (.app (.app (.app (.const ``PProd.mk [.param 0, .param 1])
  (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
/-- The constant first-component-type motive for reducing the first projection. -/
def motive : VExpr := .lam (product (.bvar 3) (.bvar 2)) (.bvar 4)
/-- The constructor branch returning the first component and ignoring the second. -/
def branch : VExpr := .lam (.bvar 3) (.lam (.bvar 3) (.bvar 1))
/-- The recursor branch obtained by applying the projection branch to both newly bound components. -/
def minor : VExpr := .lam (.bvar 3) (.lam (.bvar 3)
  (.app (.app (branch.liftN 2) (.bvar 1)) (.bvar 0)))
/-- The primitive product recursor applied to the explicit pair and first-projection branch. -/
def recursor : VExpr := .app (.app (.app (.app (.app (.const ``PProd.rec [.param 0, .param 0, .param 1])
  (.bvar 3)) (.bvar 2)) motive) minor) constructor

/-- The corresponding `PProd.casesOn` application before unfolding to the primitive recursor. -/
def casesCall : VExpr := .app (.app (.app (.app (.app (.const ``PProd.casesOn [.param 0, .param 0, .param 1])
  (.bvar 3)) (.bvar 2)) motive) constructor) branch

/-- The admitted first-projection constant applied to the explicit pair. -/
def fstCall : VExpr := .app (.app (.app (.const ``PProd.fst [.param 0, .param 1]) (.bvar 3)) (.bvar 2)) constructor

variable {env : VEnv}
    (productLookup : env.constants ``PProd = some pprodConstant)
    (mkLookup : env.constants ``PProd.mk = some mkConstant)
    (recLookup : env.constants ``PProd.rec = some prodRecConstant)
    (casesLookup : env.constants ``PProd.casesOn = some casesOn.toVConstant)

include productLookup mkLookup casesLookup in
theorem fst_unfold (definition : env.defeqs fst.toDefEq) :
    env.IsDefEq 2 context fstCall casesCall (.bvar 3) := by
  have h : env.IsDefEq 2 context (.const ``PProd.fst [.param 0, .param 1]) fst.value fst.type :=
    .extra definition (ls := [.param 0, .param 1]) (by decide) rfl
  have hα := apply_lambda_right (a := .bvar 3) h (by beta_type) (by beta_type)
  have hp := apply_lambda_right (a := .bvar 2) hα (by beta_type) (by beta_type)
  exact apply_lambda_right (a := constructor) hp (by beta_type) (by beta_type)

include productLookup mkLookup recLookup in
theorem cases_unfold (definition : env.defeqs casesOn.toDefEq) :
    env.IsDefEq 2 context casesCall recursor (.bvar 3) := by
  have h : env.IsDefEq 2 context (.const ``PProd.casesOn [.param 0, .param 0, .param 1])
      (casesOn.value.instL [.param 0, .param 0, .param 1]) (casesOn.type.instL [.param 0, .param 0, .param 1]) :=
    .extra definition (ls := [.param 0, .param 0, .param 1]) (by decide) rfl
  have hα := apply_lambda_right (a := .bvar 3) h (by beta_type) (by beta_type)
  have hp := apply_lambda_right (a := .bvar 2) hα (by beta_type) (by beta_type)
  have hm := apply_lambda_right (a := motive) hp (by beta_type) (by beta_type)
  have hs := apply_lambda_right (a := constructor) hm (by beta_type) (by beta_type)
  have hb := apply_lambda_right (a := branch) hs (by beta_type) (by beta_type)
  exact convert_eq hb (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by beta_type) (by beta_type))

include productLookup mkLookup recLookup in
theorem recursor_reduce (equation : env.defeqs prodEquation) :
    env.IsDefEq 2 context recursor (.app (.app minor (.bvar 1)) (.bvar 0)) (.bvar 3) := by
  have h : env.IsDefEq 2 context (prodEquation.lhs.instL [.param 0, .param 1, .param 0])
      (prodEquation.rhs.instL [.param 0, .param 1, .param 0]) (prodEquation.type.instL [.param 0, .param 1, .param 0]) :=
    .extra equation (ls := [.param 0, .param 1, .param 0]) (by decide) rfl
  have hα := apply_lambdas (a := .bvar 3) h (by beta_type) (by beta_type) (by beta_type)
  have hp := apply_lambdas (a := .bvar 2) hα (by beta_type) (by beta_type) (by beta_type)
  have hm := apply_lambdas (a := motive) hp (by beta_type) (by beta_type) (by beta_type)
  have hr := apply_lambdas (a := minor) hm (by beta_type) (by beta_type) (by beta_type)
  have ha := apply_lambdas (a := .bvar 1) hr (by beta_type) (by beta_type) (by beta_type)
  have hh := apply_lambdas (a := .bvar 0) ha (by beta_type) (by beta_type) (by beta_type)
  exact convert_eq hh (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by beta_type) (by beta_type))

theorem minor_reduce : env.IsDefEq 2 context (.app (.app minor (.bvar 1)) (.bvar 0))
    (.bvar 1) (.bvar 3) := by
  have hminor : env.HasType 2 context minor
      (.forallE (.bvar 3) (.forallE (.bvar 3) (.bvar 5))) := by beta_type
  have hfirst := apply_lambda_right (a := .bvar 1) hminor (by beta_type) (by beta_type)
  have hsecond := apply_lambda_right (a := .bvar 0) hfirst (by beta_type) (by beta_type)
  have hbranch : env.HasType 2 context branch
      (.forallE (.bvar 3) (.forallE (.bvar 3) (.bvar 5))) := by beta_type
  have hthird := apply_lambda_right (a := .bvar 1) hbranch (by beta_type) (by beta_type)
  have hfourth := apply_lambda_right (a := .bvar 0) hthird (by beta_type) (by beta_type)
  exact hsecond.trans hfourth

include productLookup mkLookup recLookup casesLookup in
theorem fst_reduce (fstEquation : env.defeqs fst.toDefEq)
    (casesEquation : env.defeqs casesOn.toDefEq) (recEquation : env.defeqs prodEquation) :
    env.IsDefEq 2 context fstCall (.bvar 1) (.bvar 3) :=
  (fst_unfold productLookup mkLookup casesLookup fstEquation).trans
    ((cases_unfold productLookup mkLookup recLookup casesEquation).trans
      ((recursor_reduce productLookup mkLookup recLookup recEquation).trans minor_reduce))

/-- Substitute both types and values into the reduction context, with the second value at index
zero. -/
def arguments (A B a b : VExpr) : VExpr.Subst :=
  (((VExpr.Subst.id.cons A).cons B).cons a).cons b

/-- Construct a core pair with explicitly supplied component universes, types, and values. -/
def pair (u v : VLevel) (A B a b : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``PProd.mk [u, v]) A) B) a) b

private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B a b : VExpr}
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U Γ B (.sort v))
    (ha : env.HasType U Γ a A) (hb : env.HasType U Γ b B) :
    VEnv.Ctx.SubstEq env U Γ (arguments A B a b) (arguments A B a b)
      (context.map (VExpr.instL [u, v])) := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simpa using And.intro hu hv
  have typeA : env.HasType 2 [.sort (.param 1), .sort (.param 0)]
      (.bvar 1) (.sort (.param 0)) := by beta_type
  have typeB : env.HasType 2 [.bvar 1, .sort (.param 1), .sort (.param 0)]
      (.bvar 1) (.sort (.param 1)) := by beta_type
  refine .cons (.cons (.cons (.cons .nil (VEnv.HasType.sort hu) ?_)
    (VEnv.HasType.sort hv) ?_) (typeA.instL levels) ?_) (typeB.instL levels) ?_
  · exact hA
  · exact hB
  · exact ha
  · exact hb

include productLookup mkLookup recLookup casesLookup in
/-- Instantiate the checked projection computation at arbitrary universes and arguments. -/
theorem first_rule {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B a b : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (fstEquation : env.defeqs fst.toDefEq)
    (casesEquation : env.defeqs casesOn.toDefEq) (recEquation : env.defeqs prodEquation)
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U Γ B (.sort v))
    (ha : env.HasType U Γ a A) (hb : env.HasType U Γ b B) :
    env.IsDefEq U Γ (ProductProjectionTyping.firstCall u v A B (pair u v A B a b)) a A := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simpa using And.intro hu hv
  have h := (fst_reduce productLookup mkLookup recLookup casesLookup fstEquation casesEquation recEquation).instL levels
  have out := h.subst ordered (arguments_typed hu hv hA hB ha hb) contextWF
  simpa [fstCall, constructor, pair, ProductProjectionTyping.firstCall, VExpr.instL,
    VLevel.inst, VExpr.subst, arguments, VExpr.Subst.cons] using out

/-- The reduction applies in the already constructed concrete product environment. -/
theorem base_first_rule {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B a b : VExpr}
    (contextWF : OnCtx Γ ((FiniteCertificates.environment ProductDefinitions.objects).IsType U))
    (hu : u.WF U) (hv : v.WF U)
    (hA : (FiniteCertificates.environment ProductDefinitions.objects).HasType U Γ A (.sort u))
    (hB : (FiniteCertificates.environment ProductDefinitions.objects).HasType U Γ B (.sort v))
    (ha : (FiniteCertificates.environment ProductDefinitions.objects).HasType U Γ a A)
    (hb : (FiniteCertificates.environment ProductDefinitions.objects).HasType U Γ b B) :
    (FiniteCertificates.environment ProductDefinitions.objects).IsDefEq U Γ
      (ProductProjectionTyping.firstCall u v A B (pair u v A B a b)) a A :=
  first_rule rfl rfl rfl rfl ProductDefinitions.base_ordered contextWF
    (by decide) (by decide) (by decide) hu hv hA hB ha hb

end VibeMath.Research.ProductReduction
