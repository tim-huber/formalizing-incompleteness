import Research.ChoiceDefinitions

/-! Choice is insensitive to the supplied proof of existence, and equal
predicates have equal chosen values. Both facts are checked in the core model. -/

open Lean4Lean

namespace VibeMath.Research.ChoiceCongruence

set_option maxHeartbeats 1000000

open NativeDeclarationData LogicalAdmission BetaTyping

universe u

theorem choose_congr {α : Sort u} {p q : α → Prop} (e : p = q)
    (hp : ∃ x, p x) (hq : ∃ x, q x) : Classical.choose hp = Classical.choose hq :=
  (@Eq.ndrec (α → Prop) p
    (fun r => (hr : ∃ x, r x) → @Eq α (Classical.choose hp) (Classical.choose hr))
    (fun _ => @Eq.refl α (Classical.choose hp)) q e) hq

/-- Core declaration data exported from `VibeMath.Research.ChoiceCongruence.choose_congr`. Its
header and body require separate admission proofs. -/
def declaration : VDefVal := nativeTheorem% VibeMath.Research.ChoiceCongruence.choose_congr

/-- The core function type `α → Prop`. -/
def predicateType (α : VExpr) : VExpr := .forallE α (.sort .zero)
/-- The universe of predicates on `Sort u`, represented by `max 1 u`. -/
def predicateLevel : VLevel := .max (.succ .zero) (.param 0)
/-- Apply `Classical.choose` to a type, predicate, and existential witness at universe parameter
zero. -/
def choose (α p h : VExpr) : VExpr :=
  .app (.app (.app (.const ``Classical.choose [.param 0]) α) p) h

/-- Equality of the two predicates, in the context containing the predicates and their domain. -/
def equalityBinder : VExpr := EqualityRules.eqApp predicateLevel
  (predicateType (.bvar 2)) (.bvar 1) (.bvar 0)
/-- Existence evidence for the left predicate, following the predicate-equality binder. -/
def leftBinder : VExpr := ChoiceWitness.existential (.bvar 3) (.bvar 2)
/-- Existence evidence for the right predicate, following the left existence evidence. -/
def rightBinder : VExpr := ChoiceWitness.existential (.bvar 4) (.bvar 2)
/-- Newest-first context containing right and left existence evidence, predicate equality, both
predicates, and their domain. -/
def context : List VExpr := [rightBinder, leftBinder, equalityBinder,
  predicateType (.bvar 1), predicateType (.bvar 0), .sort (.param 0)]
/-- Equality-elimination motive comparing chosen witnesses while varying the right predicate and its
existence evidence. -/
def motive : VExpr := .lam (predicateType (.bvar 5))
  (.forallE (ChoiceWitness.existential (.bvar 6) (.bvar 0))
    (EqualityRules.eqApp (.param 0) (.bvar 7)
      (choose (.bvar 7) (.bvar 6) (.bvar 3)) (choose (.bvar 7) (.bvar 1) (.bvar 0))))
/-- Existence evidence for the left predicate in the reflexive branch of predicate equality
elimination. -/
def minorBinder : VExpr := ChoiceWitness.existential (.bvar 5) (.bvar 4)
/-- Extend the congruence context by the reflexive branch's existence evidence. -/
def minorContext : List VExpr := minorBinder :: context
/-- The reflexive branch: the chosen element equals itself, independently of the proof of existence. -/
def minor : VExpr := .lam minorBinder
  (.app (.app (.const ``Eq.refl [.param 0]) (.bvar 6)) (choose (.bvar 6) (.bvar 5) (.bvar 2)))
/-- Use equality elimination on predicates to transport the reflexive chosen-witness equality. -/
def body : VExpr := .app (.app (.app (.app (.app (.app (.app
  (.const ``Eq.ndrec [.zero, predicateLevel]) (predicateType (.bvar 5))) (.bvar 4))
  motive) minor) (.bvar 3)) (.bvar 2)) (.bvar 0)

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (ndrecLookup : env.constants ``Eq.ndrec = some LogicalDefinitions.ndrec.toVConstant)
    (existsLookup : env.constants ``Exists = some existsConstant)
    (chooseLookup : env.constants ``Classical.choose = some ChoiceDefinitions.choose.toVConstant)

include eqLookup existsLookup chooseLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include existsLookup chooseLookup in
theorem proof_irrelevance : env.IsDefEq 1 minorContext
    (choose (.bvar 6) (.bvar 5) (.bvar 2)) (choose (.bvar 6) (.bvar 5) (.bvar 0)) (.bvar 6) := by
  have hc : env.HasType 1 minorContext
      (.app (.app (.const ``Classical.choose [.param 0]) (.bvar 6)) (.bvar 5))
      (.forallE (ChoiceWitness.existential (.bvar 6) (.bvar 5)) (.bvar 7)) := by beta_type
  exact VEnv.IsDefEq.appDF hc (VEnv.IsDefEq.proofIrrel (by beta_type) (by beta_type) (by beta_type))

include eqLookup reflLookup existsLookup chooseLookup in
theorem minor_typed : env.HasType 1 context minor (.app motive (.bvar 4)) := by
  apply type_at_beta (by beta_type) (by beta_type)
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc := proof_irrelevance existsLookup chooseLookup
  have he := FunctionSpace.equality_congr eqLookup (u := .param 0)
    (by decide) (by beta_type) hc.hasType.1 hc
  exact convert (by beta_type) he

include eqLookup reflLookup ndrecLookup existsLookup chooseLookup in
theorem body_typed : env.HasType 1 context body
    (EqualityRules.eqApp (.param 0) (.bvar 5)
      (choose (.bvar 5) (.bvar 4) (.bvar 1)) (choose (.bvar 5) (.bvar 3) (.bvar 0))) := by
  have hc : env.HasType 1 context (.const ``Eq.ndrec [.zero, predicateLevel])
      (LogicalDefinitions.ndrec.type.instL [.zero, predicateLevel]) := by beta_type
  have hα := VEnv.HasType.app (a := predicateType (.bvar 5)) hc (by beta_type)
  have hp := VEnv.HasType.app (a := .bvar 4) hα (by beta_type)
  have hm := VEnv.HasType.app (a := motive) hp (by beta_type)
  have hr := VEnv.HasType.app hm (minor_typed eqLookup reflLookup existsLookup chooseLookup)
  have hq := VEnv.HasType.app (a := .bvar 3) hr (by beta_type)
  have he := VEnv.HasType.app (a := .bvar 2) hq (by beta_type)
  have hb := convert he (VEnv.IsDefEq.beta (B := .sort .zero) (by beta_type) (by beta_type))
  exact VEnv.HasType.app hb (by beta_type)

include eqLookup reflLookup ndrecLookup existsLookup chooseLookup in
theorem value_typed : env.HasType declaration.uvars [] declaration.value declaration.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
      (VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)))))
  exact body_typed eqLookup reflLookup ndrecLookup existsLookup chooseLookup

/-- Extend `ChoiceDefinitions.objects` with the opaque constant `declaration`, without adding a
reduction equation. -/
def objects : List VObject := OpaqueAdmission.output ChoiceDefinitions.objects declaration

theorem step : SafeAdmission.Step (FiniteCertificates.environment ChoiceDefinitions.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl) (value_typed rfl rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ChoiceDefinitions.base_ordered

end VibeMath.Research.ChoiceCongruence
