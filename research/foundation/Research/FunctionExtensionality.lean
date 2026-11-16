import Research.FunctionEvaluationReduction

/-! Check the native Lean proof of function extensionality from quotient soundness.
This exports the existing theorem as syntax and independently derives its typing
using the modeled core rules; funext itself is not assumed as an object axiom. -/

open Lean4Lean

namespace VibeMath.Research.FunctionExtensionality

open FunctionSpace FunctionEvaluation NativeDeclarationData BetaTyping

/-- Core declaration data exported from `funext`. Its header and body require separate admission
proofs. -/
def declaration : VDefVal := nativeTheorem% funext

/-- The first dependent function's type in the domain/family context. -/
def fBinder : VExpr := function (.bvar 1) (.bvar 0)
/-- The second dependent function's type after introducing the first. -/
def gBinder : VExpr := function (.bvar 2) (.bvar 1)
/-- Pointwise equality of the two dependent functions in their extended context. -/
def hBinder : VExpr := pointwise (.param 1) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
/-- Newest-first context containing pointwise equality evidence, both functions, their codomain
family, and domain. -/
def context : List VExpr := hBinder :: gBinder :: fBinder :: FunctionSpace.context

/-- The dependent function type in the full extensionality context. -/
def functions : VExpr := function (.bvar 4) (.bvar 3)
/-- The pointwise-equality relation on that function type. -/
def equivalence : VExpr := relation (.param 1) (.bvar 4) (.bvar 3)
/-- The quotient function space used to derive function extensionality. -/
def quotient : VExpr := QuotientReduction.quotient level functions equivalence
/-- The quotient class of the first function. -/
def first : VExpr := QuotientReduction.mk level functions equivalence (.bvar 2)
/-- The quotient class of the second function. -/
def second : VExpr := QuotientReduction.mk level functions equivalence (.bvar 1)
/-- Lift the quotient evaluator across the two function binders and pointwise-equality binder. -/
def evaluate : VExpr := evaluator.liftN 3

/-- Use `Quot.sound` to equate function classes, then `congrArg` to equate their reconstructed
functions. -/
def body : VExpr :=
  .app (.app (.app (.app (.app (.app (.const ``congrArg [level, level])
    quotient) functions) first) second) evaluate)
    (.app (.app (.app (.app (.app (.const ``Quot.sound [level]) functions) equivalence)
      (.bvar 2)) (.bvar 1)) (.bvar 0))

theorem native_body : declaration.value =
    .lam (.sort (.param 0)) (.lam familyBinder (.lam fBinder (.lam gBinder (.lam hBinder body)))) := rfl

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst)
    (mkLookup : env.constants ``Quot.mk = some quotMkConst)
    (liftLookup : env.constants ``Quot.lift = some quotLiftConst)
    (liftOnLookup : env.constants ``Quot.liftOn = some ExtensionalityPrelude.liftOn.toVConstant)
    (soundLookup : env.constants ``Quot.sound = some DeclarationPolicy.quotSoundAxiom.toVConstant)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)

include eqLookup in
theorem header : declaration.toVConstant.WF env := by
  refine ⟨.zero, ?_⟩
  refine forall_prop (u := .succ (.param 0)) (by decide) (by type_tac) ?_
  refine forall_prop (u := .imax (.param 0) (.succ (.param 1))) (by decide) ?_ ?_
  · exact VEnv.HasType.forallE (by type_tac) (by type_tac)
  refine forall_prop (u := level) (by decide) ?_ ?_
  · exact FunctionSpace.function_source
  refine forall_prop (u := level) (by decide) ?_ ?_
  · exact VEnv.HasType.forallE (by type_tac) (by type_tac)
  refine forall_prop (u := .zero) (by decide) ?_ ?_
  · exact forall_prop (u := .param 0) (by decide) (by type_tac) (by type_tac)
  have hc : env.HasType 2 context (.const ``Eq [level])
      (LogicalAdmission.eqConstant.type.instL [level]) :=
    VEnv.HasType.const eqLookup (by decide) rfl
  have hF : env.HasType 2 context functions (.sort level) :=
    VEnv.HasType.forallE (by type_tac) (by type_tac)
  exact VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app hc hF) (by type_tac)) (by type_tac)

include eqLookup in
theorem context_wf : OnCtx context (env.IsType 2) :=
  ⟨⟨⟨⟨⟨trivial, _, by type_tac⟩, _, by type_tac⟩, _, FunctionSpace.function_source⟩,
    _, by type_tac⟩, _, by type_tac⟩

include eqLookup quotLookup mkLookup liftLookup liftOnLookup soundLookup congrLookup in
theorem body_typed (ordered : env.Ordered) (equation : env.defeqs quotDefEq)
    (definition : env.defeqs ExtensionalityPrelude.liftOn.toDefEq) :
    env.HasType 2 context body (EqualityRules.eqApp level functions (.bvar 2) (.bvar 1)) := by
  have hF : env.HasType 2 context functions (.sort level) :=
    FunctionSpace.function_source.weakN ordered (.zero [hBinder, gBinder, fBinder])
  have hR : env.HasType 2 context equivalence (QuotientReduction.relationType functions) :=
    (FunctionSpace.relation_source eqLookup).weakN ordered (.zero [hBinder, gBinder, fBinder])
  have hQ : env.HasType 2 context quotient (.sort level) :=
    (FunctionEvaluation.quotient_type eqLookup quotLookup).weakN ordered (.zero [hBinder, gBinder, fBinder])
  have he : env.HasType 2 context evaluate (.forallE quotient functions.lift) :=
    (FunctionEvaluation.evaluator_type eqLookup quotLookup liftOnLookup ordered).weakN ordered
      (.zero [hBinder, gBinder, fBinder])
  have firstReduction : env.IsDefEq 2 context (.app evaluate first) (.bvar 2) functions := by
    have reduction :=
      (FunctionEvaluationReduction.evaluator_reduction eqLookup quotLookup mkLookup liftLookup
        liftOnLookup ordered equation definition).weakN ordered (.zero [hBinder, gBinder])
    change env.IsDefEq 2 context (.app (evaluator.lift.liftN 2) first) (.bvar 2) functions at reduction
    simpa only [evaluate, VExpr.lift, VExpr.liftN_liftN] using reduction
  have secondReduction : env.IsDefEq 2 context (.app evaluate second) (.bvar 1) functions :=
    ((FunctionEvaluationReduction.evaluator_reduction eqLookup quotLookup mkLookup liftLookup
      liftOnLookup ordered equation definition).weakN ordered (.succ (.one (A := fBinder)))).weak ordered
  have hc : env.HasType 2 context (.const ``congrArg [level, level])
      (ExtensionalityPrelude.congruence.type.instL [level, level]) :=
    VEnv.HasType.const congrLookup (by decide) rfl
  have hFirst : env.HasType 2 context first quotient :=
    (FunctionEvaluationReduction.representative_type eqLookup mkLookup ordered).weakN ordered
      (.zero [hBinder, gBinder])
  have hSecond : env.HasType 2 context second quotient :=
    ((FunctionEvaluationReduction.representative_type eqLookup mkLookup ordered).weakN ordered
      (.succ (.one (A := fBinder)))).weak ordered
  have hr := FunctionSpace.relation_rule eqLookup ordered (context_wf eqLookup)
    (u := .param 0) (v := .param 1) (α := .bvar 4) (β := .bvar 3)
    (f := .bvar 2) (g := .bvar 1)
    (by decide) (by decide) (by type_tac) (by type_tac) (by type_tac) (by type_tac)
  have hh : env.HasType 2 context (.bvar 0) (.app (.app equivalence (.bvar 2)) (.bvar 1)) :=
    convert (by type_tac) hr.symm
  have hs : env.HasType 2 context (.const ``Quot.sound [level])
      (DeclarationPolicy.quotSoundAxiom.type.instL [level]) :=
    VEnv.HasType.const soundLookup (by decide) rfl
  have hsF := VEnv.HasType.app hs hF
  have hsR := VEnv.HasType.app hsF hR
  have hsf := VEnv.HasType.app (a := .bvar 2) hsR (by type_tac)
  have hsg := VEnv.HasType.app (a := .bvar 1) hsf (by type_tac)
  have hsh := VEnv.HasType.app hsg hh
  have result := VEnv.HasType.app
    (VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app
      (VEnv.HasType.app (VEnv.HasType.app hc hQ) hF) hFirst) hSecond) he) hsh
  exact convert result (FunctionSpace.equality_congr eqLookup (by decide) hF firstReduction secondReduction)

include eqLookup quotLookup mkLookup liftLookup liftOnLookup soundLookup congrLookup in
theorem value_typed (ordered : env.Ordered) (equation : env.defeqs quotDefEq)
    (definition : env.defeqs ExtensionalityPrelude.liftOn.toDefEq) :
    env.HasType declaration.uvars [] declaration.value declaration.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
      (VEnv.HasType.lam (by type_tac) ?_))))
  exact body_typed eqLookup quotLookup mkLookup liftLookup liftOnLookup soundLookup congrLookup
    ordered equation definition

/-- Extend `ExtensionalityPrelude.objects` with the opaque constant `declaration`, without adding a
reduction equation. -/
def objects : List VObject := OpaqueAdmission.output ExtensionalityPrelude.objects declaration

theorem quotient_equation : (FiniteCertificates.environment ExtensionalityPrelude.objects).defeqs quotDefEq := by
  decide

theorem liftOn_equation : (FiniteCertificates.environment ExtensionalityPrelude.objects).defeqs
    ExtensionalityPrelude.liftOn.toDefEq := by
  exact List.Mem.head _

theorem step : SafeAdmission.Step (FiniteCertificates.environment ExtensionalityPrelude.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl)
    (value_typed rfl rfl rfl rfl rfl rfl rfl ExtensionalityPrelude.base_ordered
      quotient_equation liftOn_equation) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ExtensionalityPrelude.base_ordered

theorem lookup : (FiniteCertificates.environment objects).constants ``funext =
    some declaration.toVConstant := rfl

theorem extends_classical : FiniteCertificates.environment ClassicalAxioms.objects ≤
    FiniteCertificates.environment objects :=
  VEnv.LE.trans ExtensionalityPrelude.history.monotone step.monotone

end VibeMath.Research.FunctionExtensionality
