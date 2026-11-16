import Research.DiaconescuPredicates

/-! Construct and admit the exact native Classical.em proposition from choice,
function extensionality, and propositional extensionality. The proof is assembled
from the separately checked Diaconescu steps; Classical.em is never an axiom. -/

open Lean4Lean

namespace VibeMath.Research.ExcludedMiddle

open NativeDeclarationData LogicalAdmission BetaTyping

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem source_em (p : Prop) : p ∨ (p → False) :=
  let U := fun x : Prop => x = True ∨ p
  let V := fun x : Prop => x = False ∨ p
  let exU : ∃ x, U x := @Exists.intro Prop U True (Or.inl (@Eq.refl Prop True))
  let exV : ∃ x, V x := @Exists.intro Prop V False (Or.inl (@Eq.refl Prop False))
  let a := Classical.choose exU
  let b := Classical.choose exV
  DiaconescuPrelude.conclude p a b
    (DiaconescuPrelude.split p a b (Classical.choose_spec exU) (Classical.choose_spec exV))
    (fun hp => ChoiceCongruence.choose_congr (DiaconescuPredicates.predicates_equal p hp) exU exV)

/-- Core declaration data exported from `VibeMath.Research.ExcludedMiddle.source_em`. Its header and
body require separate admission proofs. -/
def source : VDefVal := nativeTheorem% VibeMath.Research.ExcludedMiddle.source_em
/-- Core declaration data exported from `Not`. Its header and body require separate admission
proofs. -/
def negation : VDefVal := nativeDefinition% Not

/-- Export the constructed proof under the native `Classical.em` name and exact signature. -/
def declaration : VDefVal :=
  { source with name := ``Classical.em, type := (nativeConstant% Classical.em).type }

/-- Extract the proof body beneath the source theorem's proposition binder; later shape checks rule
out the fallback. -/
def body : VExpr := match source.value with | .lam _ b => b | _ => .sort .zero

theorem native_header : declaration.toVConstant = (nativeConstant% Classical.em) := rfl
theorem bridge_header : declaration.toVConstant = ⟨0, PropositionalRules.excludedMiddleType⟩ := rfl
theorem negation_equation : negation.toDefEq = PropositionalRules.negationEquation := rfl

open DiaconescuPredicates (one prop eqProp disj)

/-- The marked Diaconescu predicate for the ambient proposition variable. -/
def predicate (marker : VExpr) : VExpr := DiaconescuPredicates.predicate marker (.bvar 0)
/-- Existential quantification over propositions for the supplied predicate. -/
def existential (p : VExpr) : VExpr := .app (.app (.const ``Exists [one]) prop) p
/-- Eta-expand a predicate on propositions, lifting its free variables under the lambda. -/
def eta (p : VExpr) : VExpr := .lam prop (.app p.lift (.bvar 0))
/-- Witness the marked predicate at its own marker using reflexivity and the left disjunct. -/
def witness (marker : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Exists.intro [one]) prop) (predicate marker)) marker)
    (.app (.app (.app (.const ``Or.inl []) (eqProp marker marker)) (.bvar 0))
      (.app (.app (.const ``Eq.refl [one]) prop) marker))
/-- The marked predicate `fun x => x = True ∨ p`. -/
def leftPredicate : VExpr := predicate (.const ``True [])
/-- The marked predicate `fun x => x = False ∨ p`. -/
def rightPredicate : VExpr := predicate (.const ``False [])
/-- Existence evidence for the predicate marked by `True`. -/
def leftWitness : VExpr := witness (.const ``True [])
/-- Existence evidence for the predicate marked by `False`. -/
def rightWitness : VExpr := witness (.const ``False [])
/-- Apply classical choice to a predicate on propositions and its existence evidence. -/
def choose (p h : VExpr) : VExpr := .app (.app (.app (.const ``Classical.choose [one]) prop) p) h
/-- The proposition selected from the predicate marked by `True`. -/
def first : VExpr := choose leftPredicate leftWitness
/-- The proposition selected from the predicate marked by `False`. -/
def second : VExpr := choose rightPredicate rightWitness
/-- Apply `Classical.choose_spec` to recover the predicate satisfied by the selected proposition. -/
def specification (p h : VExpr) : VExpr :=
  .app (.app (.app (.const ``Classical.choose_spec [one]) prop) p) h
/-- Under the assumption `p`, use predicate equality and choice congruence to equate the two
selected propositions. -/
def equalityProof : VExpr := .lam (.bvar 0)
  (.app (.app (.app (.app (.app (.app (.const ChoiceCongruence.declaration.name [one]) prop)
    leftPredicate.lift) rightPredicate.lift)
    (.app (.app (.const DiaconescuPredicates.declaration.name []) (.bvar 1)) (.bvar 0)))
    leftWitness.lift) rightWitness.lift)

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (trueLookup : env.constants ``True = some trueConstant)
    (falseLookup : env.constants ``False = some falseConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (existsLookup : env.constants ``Exists = some existsConstant)
    (existsIntroLookup : env.constants ``Exists.intro = some existsIntroConstant)
    (chooseLookup : env.constants ``Classical.choose = some ChoiceDefinitions.choose.toVConstant)
    (specLookup : env.constants ``Classical.choose_spec = some ChoiceDefinitions.specification.toVConstant)
    (congrLookup : env.constants ChoiceCongruence.declaration.name = some ChoiceCongruence.declaration.toVConstant)
    (predicatesLookup : env.constants DiaconescuPredicates.declaration.name = some DiaconescuPredicates.declaration.toVConstant)
    (splitLookup : env.constants DiaconescuPrelude.splitting.name = some DiaconescuPrelude.splitting.toVConstant)
    (concludeLookup : env.constants DiaconescuPrelude.conclusion.name = some DiaconescuPrelude.conclusion.toVConstant)
    (notLookup : env.constants ``Not = some negation.toVConstant)

theorem negation_header : negation.toVConstant.WF env := ⟨_, by beta_type⟩

include falseLookup in
theorem negation_body : env.HasType negation.uvars [] negation.value negation.type := by beta_type

include orLookup notLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup in
theorem left_witness : env.HasType 0 [prop] leftWitness (existential (eta leftPredicate)) := by
  have hw : env.HasType 0 [prop] leftWitness (existential leftPredicate) := by beta_type
  have hc : env.HasType 0 [prop] (.app (.const ``Exists [one]) prop)
      (.forallE DiaconescuPredicates.predicateType prop) := by beta_type
  exact convert hw (VEnv.IsDefEq.appDF hc (VEnv.IsDefEq.eta
    (by beta_type : env.HasType 0 [prop] leftPredicate DiaconescuPredicates.predicateType))).symm

include eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup in
theorem right_witness : env.HasType 0 [prop] rightWitness (existential (eta rightPredicate)) := by
  have hw : env.HasType 0 [prop] rightWitness (existential rightPredicate) := by beta_type
  have hc : env.HasType 0 [prop] (.app (.const ``Exists [one]) prop)
      (.forallE DiaconescuPredicates.predicateType prop) := by beta_type
  exact convert hw (VEnv.IsDefEq.appDF hc (VEnv.IsDefEq.eta
    (by beta_type : env.HasType 0 [prop] rightPredicate DiaconescuPredicates.predicateType))).symm


include chooseLookup in
theorem choose_typed {Γ : List VExpr} {p h : VExpr}
    (hp : env.HasType 0 Γ p DiaconescuPredicates.predicateType)
    (hh : env.HasType 0 Γ h (existential (eta p))) :
    env.HasType 0 Γ (choose p h) prop := by
  have hc : env.HasType 0 Γ (.const ``Classical.choose [one])
      (ChoiceDefinitions.choose.type.instL [one]) := by beta_type
  exact VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app hc (by beta_type)) hp) hh

include specLookup in
theorem specification_typed {Γ : List VExpr} {p h : VExpr}
    (hp : env.HasType 0 Γ p DiaconescuPredicates.predicateType)
    (hh : env.HasType 0 Γ h (existential (eta p))) :
    env.HasType 0 Γ (specification p h) (.app p (choose p h)) := by
  have hc : env.HasType 0 Γ (.const ``Classical.choose_spec [one])
      (ChoiceDefinitions.specification.type.instL [one]) := by beta_type
  have out := VEnv.HasType.app (VEnv.HasType.app (VEnv.HasType.app hc
    (by beta_type : env.HasType 0 Γ prop (.sort one))) hp) hh
  simpa [VEnv.HasType, specification, choose, prop, one, VExpr.instL, VLevel.inst,
    VExpr.inst, VExpr.instVar, VExpr.inst_liftN_lo, VExpr.inst_lift, VExpr.lift] using out

include eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup in
theorem first_typed : env.HasType 0 [prop] first prop :=
  choose_typed chooseLookup (by beta_type)
    (left_witness eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup)

include eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup in
theorem second_typed : env.HasType 0 [prop] second prop :=
  choose_typed chooseLookup (by beta_type)
    (right_witness eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup)

include eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup specLookup in
theorem first_specification : env.HasType 0 [prop] (specification leftPredicate leftWitness)
    (disj (eqProp first (.const ``True [])) (.bvar 0)) := by
  have hs := specification_typed specLookup (by beta_type)
    (left_witness eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup)
  exact convert hs (VEnv.IsDefEq.beta (B := prop) (by beta_type)
    (first_typed eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup))

include eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup specLookup in
theorem second_specification : env.HasType 0 [prop] (specification rightPredicate rightWitness)
    (disj (eqProp second (.const ``False [])) (.bvar 0)) := by
  have hs := specification_typed specLookup (by beta_type)
    (right_witness eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup)
  exact convert hs (VEnv.IsDefEq.beta (B := prop) (by beta_type)
    (second_typed eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup))

include eqLookup reflLookup trueLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup
  congrLookup predicatesLookup in
theorem chosen_equal (ordered : env.Ordered) : env.HasType 0 [prop] equalityProof
    (.forallE (.bvar 0) (eqProp first.lift second.lift)) := by
  refine VEnv.HasType.lam (by beta_type) ?_
  let Γ := [.bvar 0, prop]
  have hL : env.HasType 0 Γ leftPredicate.lift DiaconescuPredicates.predicateType := by beta_type
  have hR : env.HasType 0 Γ rightPredicate.lift DiaconescuPredicates.predicateType := by beta_type
  have he : env.HasType 0 Γ
      (.app (.app (.const DiaconescuPredicates.declaration.name []) (.bvar 1)) (.bvar 0))
      (EqualityRules.eqApp one DiaconescuPredicates.predicateType leftPredicate.lift rightPredicate.lift) := by beta_type
  have heType : env.IsDefEq 0 Γ
      (EqualityRules.eqApp one DiaconescuPredicates.predicateType leftPredicate.lift rightPredicate.lift)
      (EqualityRules.eqApp (.max (.succ .zero) one) DiaconescuPredicates.predicateType leftPredicate.lift rightPredicate.lift)
      prop := by
    have hc : env.IsDefEq 0 Γ (.const ``Eq [one]) (.const ``Eq [.max (.succ .zero) one])
        (eqConstant.type.instL [one]) :=
      .constDF eqLookup (by decide) (by decide) rfl (.cons (by beta_universe) .nil)
    exact VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hc
      (by beta_type : env.HasType 0 Γ DiaconescuPredicates.predicateType (.sort one))) hL) hR
  have hc : env.HasType 0 Γ (.const ChoiceCongruence.declaration.name [one])
      (ChoiceCongruence.declaration.type.instL [one]) := by beta_type
  have hα := VEnv.HasType.app (a := prop) hc (by beta_type)
  have hU := VEnv.HasType.app hα hL
  have hV := VEnv.HasType.app hU hR
  have hp := VEnv.HasType.app hV (convert he heType)
  have hleft := VEnv.HasType.app hp
    ((left_witness eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup).weak ordered)
  exact VEnv.HasType.app hleft
    ((right_witness eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup).weak ordered)

include eqLookup reflLookup trueLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup
  chooseLookup specLookup congrLookup predicatesLookup splitLookup concludeLookup in
theorem raw_body (ordered : env.Ordered) : env.HasType 0 [prop] body
    (LeanSyntax.binary ``Or (.bvar 0) (LeanSyntax.notExpr (.bvar 0))) := by
  have ha := first_typed eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup
  have hb := second_typed eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup
  have hs : env.HasType 0 [prop] (.const DiaconescuPrelude.splitting.name []) DiaconescuPrelude.splitting.type := by beta_type
  have hsp := VEnv.HasType.app (a := .bvar 0) hs (by beta_type)
  have hsa := VEnv.HasType.app hsp ha
  have hsb := VEnv.HasType.app hsa hb
  have hU := VEnv.HasType.app hsb
    (first_specification eqLookup reflLookup trueLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup specLookup)
  have hV := VEnv.HasType.app hU
    (second_specification eqLookup reflLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup chooseLookup specLookup)
  have hc : env.HasType 0 [prop] (.const DiaconescuPrelude.conclusion.name []) DiaconescuPrelude.conclusion.type := by beta_type
  have hcp := VEnv.HasType.app (a := .bvar 0) hc (by beta_type)
  have hca := VEnv.HasType.app hcp ha
  have hcb := VEnv.HasType.app hca hb
  have hcase := VEnv.HasType.app hcb hV
  exact VEnv.HasType.app hcase
    (chosen_equal eqLookup reflLookup trueLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup
      congrLookup predicatesLookup ordered)

include falseLookup in
theorem negation_unfold (equation : env.defeqs negation.toDefEq) :
    env.IsDefEq 0 [.sort .zero] (.app (.const ``Not []) (.bvar 0))
      (LeanSyntax.notExpr (.bvar 0)) (.sort .zero) := by
  have h : env.IsDefEq 0 [.sort .zero] (.const ``Not []) negation.value negation.type :=
    .extra equation (ls := []) (by simp) rfl
  exact apply_lambda_right (a := .bvar 0) h (by beta_type) (by beta_type)



include eqLookup reflLookup trueLookup falseLookup orLookup inlLookup existsLookup existsIntroLookup
  chooseLookup specLookup congrLookup predicatesLookup splitLookup concludeLookup in
theorem value_typed (ordered : env.Ordered) (equation : env.defeqs negation.toDefEq) :
    env.HasType declaration.uvars [] declaration.value declaration.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  have hor : env.HasType 0 [.sort .zero] (.app (.const ``Or []) (.bvar 0))
      (.forallE (.sort .zero) (.sort .zero)) := by beta_type
  exact convert (raw_body eqLookup reflLookup trueLookup falseLookup orLookup inlLookup existsLookup
    existsIntroLookup chooseLookup specLookup congrLookup predicatesLookup splitLookup concludeLookup ordered)
    (VEnv.IsDefEq.appDF hor (negation_unfold falseLookup equation)).symm

/-- Extend `DiaconescuPredicates.objects` with the constant and defining equation of `negation`. -/
def negationObjects : List VObject := DefinitionAdmission.output DiaconescuPredicates.objects negation
/-- Extend `negationObjects` with the opaque constant `declaration`, without adding a reduction
equation. -/
def objects : List VObject := OpaqueAdmission.output negationObjects declaration

theorem negation_step : SafeAdmission.Step (FiniteCertificates.environment DiaconescuPredicates.objects)
    (.def negation) (FiniteCertificates.environment negationObjects) :=
  DefinitionAdmission.step _ _ negation_header (negation_body rfl) rfl

theorem step : SafeAdmission.Step (FiniteCertificates.environment negationObjects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl)
    (value_typed rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (negation_step.ordered DiaconescuPredicates.base_ordered) (by decide)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment DiaconescuPredicates.objects)
    [.def negation, .opaque declaration] (FiniteCertificates.environment objects) :=
  .cons negation_step (.cons step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered DiaconescuPredicates.base_ordered

end VibeMath.Research.ExcludedMiddle
