import Research.SubtypeDefinitions
import Research.BetaTypeTactic

/-! The native subtype value projection computes on an explicit constructor. -/

open Lean4Lean

namespace VibeMath.Research.SubtypeReduction

open ClassicalAdmission SubtypeDefinitions BetaTyping

/-- Newest-first context containing predicate evidence, its witness, the predicate, and the
underlying type. -/
def context : List VExpr := [.app (.bvar 1) (.bvar 0), .bvar 1,
  .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
/-- Build the explicit subtype value from the witness and predicate evidence in the reduction
context. -/
def constructor : VExpr := .app (.app (.app (.app (.const ``Subtype.mk [.param 0])
  (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
/-- The constant underlying-type motive used when reducing subtype-value projection. -/
def motive : VExpr := .lam (subtype (.bvar 3) (.bvar 2)) (.bvar 4)
/-- The projection branch selecting the constructor's witness. -/
def branch : VExpr := .lam (.bvar 3) (.lam (.app (.bvar 3) (.bvar 0)) (.bvar 1))
/-- The primitive recursor branch obtained by applying the projection branch to the new witness and
proof. -/
def minor : VExpr := .lam (.bvar 3) (.lam (.app (.bvar 3) (.bvar 0))
  (.app (.app (branch.liftN 2) (.bvar 1)) (.bvar 0)))
/-- The primitive subtype recursor applied to the explicit constructor and projection branch. -/
def recursor : VExpr := .app (.app (.app (.app (.app (.const ``Subtype.rec [.param 0, .param 0])
  (.bvar 3)) (.bvar 2)) motive) minor) constructor

/-- The corresponding `Subtype.casesOn` call before unfolding to the primitive recursor. -/
def casesCall : VExpr := .app (.app (.app (.app (.app (.const ``Subtype.casesOn [.param 0, .param 0])
  (.bvar 3)) (.bvar 2)) motive) constructor) branch

/-- The admitted `Subtype.val` constant applied to the explicit subtype constructor. -/
def valCall : VExpr := .app (.app (.app (.const ``Subtype.val [.param 0]) (.bvar 3)) (.bvar 2)) constructor

variable {env : VEnv}
    (subtypeLookup : env.constants ``Subtype = some subtypeConstant)
    (mkLookup : env.constants ``Subtype.mk = some subtypeMkConstant)
    (recLookup : env.constants ``Subtype.rec = some subtypeRecConstant)
    (casesLookup : env.constants ``Subtype.casesOn = some casesOn.toVConstant)

include subtypeLookup mkLookup casesLookup in
theorem val_unfold (definition : env.defeqs val.toDefEq) :
    env.IsDefEq 1 context valCall casesCall (.bvar 3) := by
  have h : env.IsDefEq 1 context (.const ``Subtype.val [.param 0]) val.value val.type :=
    .extra definition (ls := [.param 0]) (by decide) rfl
  have hα := apply_lambda_right (a := .bvar 3) h (by beta_type) (by beta_type)
  have hp := apply_lambda_right (a := .bvar 2) hα (by beta_type) (by beta_type)
  exact apply_lambda_right (a := constructor) hp (by beta_type) (by beta_type)

include subtypeLookup mkLookup recLookup in
theorem cases_unfold (definition : env.defeqs casesOn.toDefEq) :
    env.IsDefEq 1 context casesCall recursor (.bvar 3) := by
  have h : env.IsDefEq 1 context (.const ``Subtype.casesOn [.param 0, .param 0])
      (casesOn.value.instL [.param 0, .param 0]) (casesOn.type.instL [.param 0, .param 0]) :=
    .extra definition (ls := [.param 0, .param 0]) (by decide) rfl
  have hα := apply_lambda_right (a := .bvar 3) h (by beta_type) (by beta_type)
  have hp := apply_lambda_right (a := .bvar 2) hα (by beta_type) (by beta_type)
  have hm := apply_lambda_right (a := motive) hp (by beta_type) (by beta_type)
  have hs := apply_lambda_right (a := constructor) hm (by beta_type) (by beta_type)
  have hb := apply_lambda_right (a := branch) hs (by beta_type) (by beta_type)
  exact convert_eq hb (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by beta_type) (by beta_type))

include subtypeLookup mkLookup recLookup in
theorem recursor_reduce (equation : env.defeqs subtypeEquation) :
    env.IsDefEq 1 context recursor (.app (.app minor (.bvar 1)) (.bvar 0)) (.bvar 3) := by
  have h : env.IsDefEq 1 context (subtypeEquation.lhs.instL [.param 0, .param 0])
      (subtypeEquation.rhs.instL [.param 0, .param 0]) (subtypeEquation.type.instL [.param 0, .param 0]) :=
    .extra equation (ls := [.param 0, .param 0]) (by decide) rfl
  have hα := apply_lambdas (a := .bvar 3) h (by beta_type) (by beta_type) (by beta_type)
  have hp := apply_lambdas (a := .bvar 2) hα (by beta_type) (by beta_type) (by beta_type)
  have hm := apply_lambdas (a := motive) hp (by beta_type) (by beta_type) (by beta_type)
  have hr := apply_lambdas (a := minor) hm (by beta_type) (by beta_type) (by beta_type)
  have ha := apply_lambdas (a := .bvar 1) hr (by beta_type) (by beta_type) (by beta_type)
  have hh := apply_lambdas (a := .bvar 0) ha (by beta_type) (by beta_type) (by beta_type)
  exact convert_eq hh (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by beta_type) (by beta_type))

theorem minor_reduce : env.IsDefEq 1 context (.app (.app minor (.bvar 1)) (.bvar 0))
    (.bvar 1) (.bvar 3) := by
  have hminor : env.HasType 1 context minor
      (.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0)) (.bvar 5))) := by beta_type
  have hfirst := apply_lambda_right (a := .bvar 1) hminor (by beta_type) (by beta_type)
  have hsecond := apply_lambda_right (a := .bvar 0) hfirst (by beta_type) (by beta_type)
  have hbranch : env.HasType 1 context branch
      (.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0)) (.bvar 5))) := by beta_type
  have hthird := apply_lambda_right (a := .bvar 1) hbranch (by beta_type) (by beta_type)
  have hfourth := apply_lambda_right (a := .bvar 0) hthird (by beta_type) (by beta_type)
  exact hsecond.trans hfourth

include subtypeLookup mkLookup recLookup casesLookup in
theorem val_reduce (valEquation : env.defeqs val.toDefEq)
    (casesEquation : env.defeqs casesOn.toDefEq) (recEquation : env.defeqs subtypeEquation) :
    env.IsDefEq 1 context valCall (.bvar 1) (.bvar 3) :=
  (val_unfold subtypeLookup mkLookup casesLookup valEquation).trans
    ((cases_unfold subtypeLookup mkLookup recLookup casesEquation).trans
      ((recursor_reduce subtypeLookup mkLookup recLookup recEquation).trans minor_reduce))

end VibeMath.Research.SubtypeReduction
