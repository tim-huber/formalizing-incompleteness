import Research.FunctionEvaluation

/-! The checked quotient evaluator recovers each represented function. -/

open Lean4Lean

namespace VibeMath.Research.FunctionEvaluationReduction

open FunctionSpace FunctionEvaluation BetaTyping

/-- A representative dependent function in the domain/family context. -/
def functionBinder : VExpr := function (.bvar 1) (.bvar 0)
/-- Extend the domain/family context by a representative function. -/
def context : List VExpr := functionBinder :: FunctionSpace.context
/-- Extend the representative context by an argument from the domain. -/
def argumentContext : List VExpr := .bvar 2 :: context
/-- Inject the chosen function into the quotient by pointwise equality. -/
def representative : VExpr := QuotientReduction.mk level
  (function (.bvar 2) (.bvar 1)) (relation (.param 1) (.bvar 2) (.bvar 1)) (.bvar 0)

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst)
    (mkLookup : env.constants ``Quot.mk = some quotMkConst)
    (liftLookup : env.constants ``Quot.lift = some quotLiftConst)
    (liftOnLookup : env.constants ``Quot.liftOn = some ExtensionalityPrelude.liftOn.toVConstant)

include eqLookup mkLookup in
theorem representative_type (ordered : env.Ordered) : env.HasType 2 context representative quotientBinder.lift := by
  have hc : env.HasType 2 context (.const ``Quot.mk [level]) (quotMkConst.type.instL [level]) :=
    VEnv.HasType.const mkLookup (by decide) rfl
  have hf := (FunctionSpace.function_source (env := env)).weak (B := functionBinder) ordered
  have hr := (FunctionSpace.relation_source eqLookup).weak (B := functionBinder) ordered
  exact VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app hc hf) hr) (by type_tac)

theorem argument_context_wf : OnCtx argumentContext (env.IsType 2) :=
  ⟨⟨⟨⟨trivial, _, by type_tac⟩, _, by type_tac⟩, _, FunctionSpace.function_source⟩, _, by type_tac⟩

include eqLookup quotLookup mkLookup liftLookup in
theorem body_reduction (ordered : env.Ordered) (equation : env.defeqs quotDefEq)
    (definition : env.defeqs ExtensionalityPrelude.liftOn.toDefEq) :
    env.IsDefEq 2 argumentContext
      (QuotientReduction.liftOn level (.param 1) functions equivalence
        (.app (.bvar 2) (.bvar 0)) evaluate respect representative.lift)
      (.app (.bvar 1) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) := by
  have hq := representative_type eqLookup mkLookup ordered
  have hF : env.HasType 2 argumentContext functions (.sort level) :=
    ((functions_type eqLookup quotLookup ordered).weakN ordered
      (.succ (.succ (.one (A := functionBinder))))).instN ordered (.succ .zero) hq
  have hR : env.HasType 2 argumentContext equivalence (QuotientReduction.relationType functions) :=
    ((equivalence_type eqLookup quotLookup ordered).weakN ordered
      (.succ (.succ (.one (A := functionBinder))))).instN ordered (.succ .zero) hq
  have he : env.HasType 2 argumentContext evaluate
      (QuotientReduction.functionType functions (.app (.bvar 2) (.bvar 0))) :=
    ((evaluate_type eqLookup quotLookup ordered).weakN ordered
      (.succ (.succ (.one (A := functionBinder))))).instN ordered (.succ .zero) hq
  have hc : env.HasType 2 argumentContext respect
      (QuotientReduction.respects (.param 1) functions equivalence
        (.app (.bvar 2) (.bvar 0)) evaluate) :=
    ((respect_type eqLookup quotLookup ordered).weakN ordered
      (.succ (.succ (.one (A := functionBinder))))).instN ordered (.succ .zero) hq
  have reduction := QuotientReduction.liftOn_rule eqLookup quotLookup mkLookup liftLookup
    ordered argument_context_wf equation definition (by decide) (by decide)
    hF hR (by type_tac) he hc (by type_tac : env.HasType 2 argumentContext (.bvar 1) functions)
  refine reduction.trans ?_
  refine VEnv.IsDefEq.beta (B := .app (.bvar 3) (.bvar 1)) ?_ ?_ <;> type_tac

include eqLookup quotLookup mkLookup liftLookup liftOnLookup in
theorem evaluator_reduction (ordered : env.Ordered) (equation : env.defeqs quotDefEq)
    (definition : env.defeqs ExtensionalityPrelude.liftOn.toDefEq) :
    env.IsDefEq 2 context (.app evaluator.lift representative) (.bvar 0)
      (function (.bvar 2) (.bvar 1)) := by
  have hinner : env.HasType 2 (quotientBinder :: FunctionSpace.context)
      (.lam (.bvar 2) body) (function (.bvar 2) (.bvar 1)) :=
    VEnv.HasType.lam (by type_tac) (body_type eqLookup quotLookup liftOnLookup ordered)
  have initial := VEnv.IsDefEq.beta (hinner.weakN ordered (.succ (.one (A := functionBinder))))
    (representative_type eqLookup mkLookup ordered)
  have pointwiseReduction := VEnv.IsDefEq.lamDF
    (by type_tac : env.HasType 2 context (.bvar 2) (.sort (.param 0)))
    (body_reduction eqLookup quotLookup mkLookup liftLookup ordered equation definition)
  have eta : env.IsDefEq 2 context (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0))) (.bvar 0)
      (function (.bvar 2) (.bvar 1)) :=
    VEnv.IsDefEq.eta (by type_tac : env.HasType 2 context (.bvar 0) (function (.bvar 2) (.bvar 1)))
  exact initial.trans (pointwiseReduction.trans eta)

end VibeMath.Research.FunctionEvaluationReduction
