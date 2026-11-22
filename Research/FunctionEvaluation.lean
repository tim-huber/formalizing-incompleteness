import Research.FunctionSpace

/-!
Check the evaluator used in Lean's quotient proof of function extensionality.
The quotient identifies functions by pointwise equality, so evaluation respects
its relation. The evaluator computation and final funext theorem are proved in the next modules.
-/

open Lean4Lean

namespace VibeMath.Research.FunctionEvaluation

open FunctionSpace BetaTyping

/-- The universe `imax u v` of the dependent function space being quotiented. -/
def level : VLevel := .imax (.param 0) (.param 1)
/-- The quotient of dependent functions by pointwise equality, in the domain/family context. -/
def quotientBinder : VExpr := QuotientReduction.quotient level
  (function (.bvar 1) (.bvar 0)) (relation (.param 1) (.bvar 1) (.bvar 0))
/-- Newest-first context containing an evaluation argument, a quotient class, the codomain family,
and its domain. -/
def context : List VExpr := .bvar 2 :: quotientBinder :: FunctionSpace.context

/-- The dependent function type lifted to the evaluation context. -/
def functions : VExpr := function (.bvar 3) (.bvar 2)
/-- Pointwise equality of dependent functions in the evaluation context. -/
def equivalence : VExpr := relation (.param 1) (.bvar 3) (.bvar 2)
/-- Evaluate a function representative at the argument already present in the context. -/
def evaluate : VExpr := .lam functions (.app (.bvar 0) (.bvar 1))
/-- Extend the evaluation context by two representatives and a proof that they agree pointwise. -/
def respectContext : List VExpr :=
  .app (.app (equivalence.liftN 2) (.bvar 1)) (.bvar 0) :: functions.lift :: functions :: context

/-- Show evaluation respects the quotient relation by applying the pointwise equality proof at the
selected argument. -/
def respect : VExpr := .lam functions (.lam functions.lift
  (.lam (.app (.app (equivalence.liftN 2) (.bvar 1)) (.bvar 0)) (.app (.bvar 0) (.bvar 3))))

/-- Lift representative evaluation through the quotient using the explicit respect proof. -/
def body : VExpr := QuotientReduction.liftOn level (.param 1) functions equivalence
  (.app (.bvar 2) (.bvar 0)) evaluate respect (.bvar 1)
/-- Abstract the quotient class and argument to obtain the function-valued quotient evaluator. -/
def evaluator : VExpr := .lam quotientBinder (.lam (.bvar 2) body)

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst)
    (liftOnLookup : env.constants ``Quot.liftOn = some ExtensionalityPrelude.liftOn.toVConstant)

include eqLookup quotLookup in
theorem quotient_type : env.HasType 2 FunctionSpace.context quotientBinder (.sort level) := by
  have hc : env.HasType 2 FunctionSpace.context (.const ``Quot [level]) (quotConst.type.instL [level]) :=
    VEnv.HasType.const quotLookup (by decide) rfl
  exact VEnv.HasType.app (VEnv.HasType.app hc FunctionSpace.function_source)
    (FunctionSpace.relation_source eqLookup)

include eqLookup quotLookup in
theorem context_wf : OnCtx context (env.IsType 2) :=
  ⟨⟨⟨⟨trivial, _, by type_tac⟩, _, by type_tac⟩, _, quotient_type eqLookup quotLookup⟩,
    _, by type_tac⟩

include eqLookup quotLookup in
theorem functions_type (ordered : env.Ordered) : env.HasType 2 context functions (.sort level) :=
  FunctionSpace.function_typed ordered (context_wf eqLookup quotLookup)
    (by decide) (by decide) (by type_tac) (by type_tac)

include eqLookup quotLookup in
theorem equivalence_type (ordered : env.Ordered) : env.HasType 2 context equivalence
    (QuotientReduction.relationType functions) :=
  FunctionSpace.relation_typed eqLookup ordered (context_wf eqLookup quotLookup)
    (u := .param 0) (v := .param 1) (by decide) (by decide) (by type_tac) (by type_tac)

include eqLookup quotLookup in
theorem evaluate_type (ordered : env.Ordered) : env.HasType 2 context evaluate
    (QuotientReduction.functionType functions (.app (.bvar 2) (.bvar 0))) :=
  VEnv.HasType.lam (functions_type eqLookup quotLookup ordered) (by type_tac)

include eqLookup quotLookup in
theorem respect_context_wf (ordered : env.Ordered) : OnCtx respectContext (env.IsType 2) := by
  have hF := functions_type eqLookup quotLookup ordered
  have hFF := hF.weak (B := functions) ordered
  have hctx : OnCtx (functions.lift :: functions :: context) (env.IsType 2) :=
    ⟨⟨context_wf eqLookup quotLookup, _, hF⟩, _, hFF⟩
  have hr := FunctionSpace.relation_typed eqLookup ordered hctx
    (u := .param 0) (v := .param 1) (α := .bvar 5) (β := .bvar 4)
    (by decide) (by decide) (by type_tac) (by type_tac)
  have hp := VEnv.HasType.app (a := .bvar 0)
    (VEnv.HasType.app (a := .bvar 1) hr (by type_tac)) (by type_tac)
  exact ⟨hctx, _, hp⟩

include eqLookup quotLookup in
theorem respect_type (ordered : env.Ordered) : env.HasType 2 context respect
    (QuotientReduction.respects (.param 1) functions equivalence
      (.app (.bvar 2) (.bvar 0)) evaluate) := by
  have hF := functions_type eqLookup quotLookup ordered
  have hctx := respect_context_wf eqLookup quotLookup ordered
  refine VEnv.HasType.lam hF (VEnv.HasType.lam (hF.weak ordered) (VEnv.HasType.lam (u := hctx.2.choose) ?_ ?_))
  · exact hctx.2.choose_spec
  · have reduced := FunctionSpace.relation_rule eqLookup ordered hctx
      (u := .param 0) (v := .param 1) (α := .bvar 6) (β := .bvar 5)
      (f := .bvar 2) (g := .bvar 1)
      (by decide) (by decide) (by type_tac) (by type_tac) (by type_tac) (by type_tac)
    have hh : env.HasType 2 respectContext (.bvar 0)
        (pointwise (.param 1) (.bvar 6) (.bvar 5) (.bvar 2) (.bvar 1)) :=
      convert (by type_tac) reduced
    have hx := VEnv.HasType.app (a := .bvar 3) hh (by type_tac)
    have leftBeta : env.IsDefEq 2 respectContext
        (.app (.lam (function (.bvar 6) (.bvar 5)) (.app (.bvar 0) (.bvar 4))) (.bvar 2))
        (.app (.bvar 2) (.bvar 3)) (.app (.bvar 5) (.bvar 3)) := by
      refine VEnv.IsDefEq.beta
        (B := .app (.bvar 6) (.bvar 4)) ?_ ?_ <;> type_tac
    have rightBeta : env.IsDefEq 2 respectContext
        (.app (.lam (function (.bvar 6) (.bvar 5)) (.app (.bvar 0) (.bvar 4))) (.bvar 1))
        (.app (.bvar 1) (.bvar 3)) (.app (.bvar 5) (.bvar 3)) := by
      refine VEnv.IsDefEq.beta
        (B := .app (.bvar 6) (.bvar 4)) ?_ ?_ <;> type_tac
    have eqβ := FunctionSpace.equality_congr eqLookup (u := .param 1)
      (by decide) (by type_tac) leftBeta rightBeta
    exact convert hx eqβ.symm

include eqLookup quotLookup liftOnLookup in
theorem body_type (ordered : env.Ordered) : env.HasType 2 context body (.app (.bvar 2) (.bvar 0)) := by
  have hc : env.HasType 2 context (.const ``Quot.liftOn [level, .param 1])
      (ExtensionalityPrelude.liftOn.type.instL [level, .param 1]) :=
    VEnv.HasType.const liftOnLookup (by decide) rfl
  have hα := VEnv.HasType.app hc (functions_type eqLookup quotLookup ordered)
  have hβ := VEnv.HasType.app (a := .app (.bvar 2) (.bvar 0)) hα (by type_tac)
  have hr := VEnv.HasType.app hβ (equivalence_type eqLookup quotLookup ordered)
  have hq := VEnv.HasType.app (a := .bvar 1) hr (by type_tac)
  have hf := VEnv.HasType.app hq (evaluate_type eqLookup quotLookup ordered)
  exact VEnv.HasType.app hf (respect_type eqLookup quotLookup ordered)

include eqLookup quotLookup liftOnLookup in
theorem evaluator_type (ordered : env.Ordered) : env.HasType 2 FunctionSpace.context evaluator
    (.forallE quotientBinder (function (.bvar 2) (.bvar 1))) :=
  VEnv.HasType.lam (quotient_type eqLookup quotLookup)
    (VEnv.HasType.lam (by type_tac) (body_type eqLookup quotLookup liftOnLookup ordered))

end VibeMath.Research.FunctionEvaluation
