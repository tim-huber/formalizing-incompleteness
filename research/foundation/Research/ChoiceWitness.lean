import Research.FunctionExtensionality

/-!
Construct the witness package used by native Classical.indefiniteDescription.
The auxiliary proposition uses an explicitly checked Exists.elim proof rather
than requiring the private compiled matcher. Its native name and full header
are retained; it is admitted opaquely with no defining equation.
-/

open Lean4Lean

namespace VibeMath.Research.ChoiceWitness

open NativeDeclarationData ClassicalAdmission LogicalAdmission BetaTyping

def subtype (α p : VExpr) : VExpr := .app (.app (.const ``Subtype [.param 0]) α) p
def predicate (α p : VExpr) : VExpr := .lam α (.app p.lift (.bvar 0))
def existential (α p : VExpr) : VExpr := .app (.app (.const ``Exists [.param 0]) α) (predicate α p)
def context : List VExpr := [existential (.bvar 1) (.bvar 0),
  .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
def subtypeLevel : VLevel := .max (.succ .zero) (.param 0)
def target (α p : VExpr) : VExpr :=
  .app (.const ``Nonempty [subtypeLevel]) (subtype α (predicate α p))

def constructor : VExpr :=
  .app (.app (.app (.app (.const ``Subtype.mk [.param 0]) (.bvar 4))
    (predicate (.bvar 4) (.bvar 3))) (.bvar 1)) (.bvar 0)
def branch : VExpr := .lam (.bvar 2) (.lam (.app (.bvar 2) (.bvar 0))
  (.app (.app (.const ``Nonempty.intro [subtypeLevel])
    (subtype (.bvar 4) (predicate (.bvar 4) (.bvar 3)))) constructor))
def body : VExpr := .app (.app (.app (.app (.app (.const ``Exists.elim [.param 0])
  (.bvar 2)) (.bvar 1)) (target (.bvar 2) (.bvar 1))) (.bvar 0)) branch

-- This exact private header belongs to the pinned native definition below.
set_option linter.auxLemma false in
def witness : VDefVal :=
  { name := ``Classical.indefiniteDescription._proof_1, uvars := 1,
    type := (nativeConstant% Classical.indefiniteDescription._proof_1).type,
    value := .lam (.sort (.param 0)) (.lam (.forallE (.bvar 0) (.sort .zero))
      (.lam (existential (.bvar 1) (.bvar 0)) body)) }

def description : VDefVal := nativeDefinition% Classical.indefiniteDescription

variable {env : VEnv}
    (existsLookup : env.constants ``Exists = some existsConstant)
    (elimLookup : env.constants ``Exists.elim = some LogicalEliminators.existsElim.toVConstant)
    (subtypeLookup : env.constants ``Subtype = some subtypeConstant)
    (mkLookup : env.constants ``Subtype.mk = some subtypeMkConstant)
    (nonemptyLookup : env.constants ``Nonempty = some nonemptyConstant)
    (introLookup : env.constants ``Nonempty.intro = some nonemptyIntroConstant)
    (choiceLookup : env.constants ``Classical.choice = some DeclarationPolicy.choiceAxiom.toVConstant)
    (witnessLookup : env.constants witness.name = some witness.toVConstant)

include existsLookup subtypeLookup nonemptyLookup in
theorem witness_header : witness.toVConstant.WF env := ⟨_, by type_tac⟩

include subtypeLookup mkLookup introLookup in
theorem branch_typed : env.HasType 1 context branch
    (.forallE (.bvar 2) (.forallE (.app (.bvar 2) (.bvar 0)) (target (.bvar 4) (.bvar 3)))) := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
  let Γ := .app (.bvar 2) (.bvar 0) :: .bvar 2 :: context
  have hc : env.HasType 1 Γ (.const ``Subtype.mk [.param 0])
      (subtypeMkConstant.type.instL [.param 0]) := by type_tac
  have hα := VEnv.HasType.app (a := .bvar 4) hc (by type_tac)
  have hp := VEnv.HasType.app (a := predicate (.bvar 4) (.bvar 3)) hα (by type_tac)
  have ha := VEnv.HasType.app (a := .bvar 1) hp (by type_tac)
  have hh : env.HasType 1 Γ (.bvar 0) (.app (predicate (.bvar 4) (.bvar 3)) (.bvar 1)) :=
    type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have hi := VEnv.HasType.app ha hh
  have hn : env.HasType 1 Γ (.const ``Nonempty.intro [subtypeLevel])
      (nonemptyIntroConstant.type.instL [subtypeLevel]) := by type_tac
  exact VEnv.HasType.app (VEnv.HasType.app hn (by type_tac)) hi

include existsLookup elimLookup subtypeLookup mkLookup nonemptyLookup introLookup in
theorem witness_body : env.HasType witness.uvars [] witness.value witness.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) ?_))
  have hc : env.HasType 1 context (.const ``Exists.elim [.param 0])
      (LogicalEliminators.existsElim.type.instL [.param 0]) := by type_tac
  have hα := VEnv.HasType.app (a := .bvar 2) hc (by type_tac)
  have hp := VEnv.HasType.app (a := .bvar 1) hα (by type_tac)
  have ht := VEnv.HasType.app (a := target (.bvar 2) (.bvar 1)) hp (by type_tac)
  have hh := VEnv.HasType.app (a := .bvar 0) ht (by type_tac)
  exact VEnv.HasType.app hh (branch_typed subtypeLookup mkLookup introLookup)

include existsLookup subtypeLookup in
theorem description_header : description.toVConstant.WF env := ⟨_, by type_tac⟩

include existsLookup subtypeLookup choiceLookup witnessLookup in
theorem description_body : env.HasType description.uvars [] description.value description.type := by type_tac

def witnessObjects : List VObject := OpaqueAdmission.output FunctionExtensionality.objects witness
def objects : List VObject := DefinitionAdmission.output witnessObjects description

theorem witness_step : SafeAdmission.Step (FiniteCertificates.environment FunctionExtensionality.objects)
    (.opaque witness) (FiniteCertificates.environment witnessObjects) :=
  OpaqueAdmission.step _ _ (witness_header rfl rfl rfl) (witness_body rfl rfl rfl rfl rfl rfl) rfl

theorem description_step : SafeAdmission.Step (FiniteCertificates.environment witnessObjects)
    (.def description) (FiniteCertificates.environment objects) :=
  DefinitionAdmission.step _ _ (description_header rfl rfl) (description_body rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment FunctionExtensionality.objects)
    [.opaque witness, .def description] (FiniteCertificates.environment objects) :=
  .cons witness_step (.cons description_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered FunctionExtensionality.base_ordered

end VibeMath.Research.ChoiceWitness
