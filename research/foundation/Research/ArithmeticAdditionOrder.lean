import Research.ArithmeticAdditionOne

/-! Addition preserves strict order. Natural induction and equality transport
supply the implication; excluded middle supplies Foundation's exact normal form. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticAdditionOrder

open NativeDeclarationData BetaTyping
open ArithmeticIrreflexivity (cast_back)
open ArithmeticAdditionZero (addition_zero)
open ArithmeticAdditionRecursion (addition_successor)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Adding the same final summand preserves a strict inequality. -/
theorem strict_add (x y z : Nat) (h : Nat.lt x y) : Nat.lt (Nat.add x z) (Nat.add y z) :=
  @Nat.rec (fun z => Nat.lt (Nat.add x z) (Nat.add y z))
    (cast_back (fun a => Nat.lt a (Nat.add y Nat.zero)) (Nat.add x Nat.zero) x (addition_zero x)
      (cast_back (fun b => Nat.lt x b) (Nat.add y Nat.zero) y (addition_zero y) h))
    (fun z ih => cast_back (fun a => Nat.lt a (Nat.add y (Nat.succ z)))
      (Nat.add x (Nat.succ z)) (Nat.succ (Nat.add x z)) (addition_successor x z)
      (cast_back (fun b => Nat.lt (Nat.succ (Nat.add x z)) b)
        (Nat.add y (Nat.succ z)) (Nat.succ (Nat.add y z)) (addition_successor y z)
        (ArithmeticTrichotomy.strict_successor (Nat.add x z) (Nat.add y z) ih))) z

/-- Foundation represents an implication as a disjunction with a negated premise. -/
theorem strict_add_nnf (x y z : Nat) :
    (Nat.lt x y → False) ∨ Nat.lt (Nat.add x z) (Nat.add y z) :=
  ArithmeticPositiveOne.implication_nnf (Nat.lt x y)
    (Nat.lt (Nat.add x z) (Nat.add y z)) (strict_add x y z) (Classical.em (Nat.lt x y))

/-- Exported implication, whose body is independently checked below. -/
def implication : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionOrder.strict_add
/-- Exported witness in the exact translated normal form. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionOrder.strict_add_nnf

theorem witness_type : witness.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addLtAdd := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (castLookup : env.constants ArithmeticIrreflexivity.castBack.name =
      some ArithmeticIrreflexivity.castBack.toVConstant)
    (succOrderLookup : env.constants ArithmeticTrichotomy.strict.name =
      some ArithmeticTrichotomy.strict.toVConstant)
    (addZeroLookup : env.constants ArithmeticAdditionZero.witness.name =
      some ArithmeticAdditionZero.witness.toVConstant)
    (addSuccLookup : env.constants ArithmeticAdditionRecursion.witness.name =
      some ArithmeticAdditionRecursion.witness.toVConstant)
    (falseLookup : env.constants ``False = some LogicalAdmission.falseConstant)
    (orLookup : env.constants ``Or = some LogicalAdmission.orConstant)
    (implicationLookup : env.constants implication.name = some implication.toVConstant)
    (nnfLookup : env.constants ArithmeticPositiveOne.implication.name =
      some ArithmeticPositiveOne.implication.toVConstant)

include natLookup addLookup ltLookup in
theorem implication_header : implication.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup addLookup ltLookup
    castLookup succOrderLookup addZeroLookup addSuccLookup in
theorem implication_body : env.HasType implication.uvars [] implication.value implication.type := by
  beta_type

include natLookup addLookup ltLookup falseLookup orLookup in
theorem witness_header : witness.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup addLookup ltLookup implicationLookup nnfLookup in
theorem witness_body (S : PropositionalRules.Signature env) :
    env.HasType witness.uvars [] witness.value witness.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  let number := NatRecursorReduction.number
  let p := NatOrderProofs.lt (.bvar 2) (.bvar 1)
  let q := NatOrderProofs.lt (NatAddReduction.addition (.bvar 2) (.bvar 0))
    (NatAddReduction.addition (.bvar 1) (.bvar 0))
  have hc : env.HasType 0 [number, number, number]
      (.const ArithmeticPositiveOne.implication.name [])
      (ArithmeticPositiveOne.implication.type.instL []) := by beta_type
  have hp := VEnv.HasType.app (a := p) hc (by beta_type)
  have hq := VEnv.HasType.app (a := q) hp (by beta_type)
  have hf := VEnv.HasType.app
    (a := .app (.app (.app (.const implication.name []) (.bvar 2)) (.bvar 1)) (.bvar 0))
    hq (by beta_type)
  exact VEnv.HasType.app hf (S.excluded_middle (p := p) (by beta_type))

/-- Admit the body-checked strict-order implication. -/
def implicationObjects : List VObject := OpaqueAdmission.output ArithmeticAdditionOne.objects implication
/-- Admit the exact normalized arithmetic sentence. -/
def objects : List VObject := OpaqueAdmission.output implicationObjects witness

theorem implication_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticAdditionOne.objects)
    (.opaque implication) (FiniteCertificates.environment implicationObjects) :=
  OpaqueAdmission.step _ _ (implication_header rfl rfl rfl)
    (implication_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

/-- The known environment contains all previously checked classical proof rules. -/
private theorem logic : PropositionalRules.Signature (FiniteCertificates.environment implicationObjects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

theorem witness_step : SafeAdmission.Step (FiniteCertificates.environment implicationObjects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (witness_header rfl rfl rfl rfl rfl)
    (witness_body rfl rfl rfl rfl rfl logic) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticAdditionOne.objects)
    [.opaque implication, .opaque witness] (FiniteCertificates.environment objects) :=
  .cons implication_step (.cons witness_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticAdditionOne.base_ordered

/-- The tenth arithmetic witness has exactly Foundation's translated type. -/
theorem addLtAdd : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addLtAdd) := by
  refine ⟨.const witness.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const witness.name [])
      (witness.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← witness_type]
  simpa [witness, VExpr.instL, VLevel.inst] using hc

/-- Preserve all earlier arithmetic witnesses through this checked extension. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticAdditionOne.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono history.monotone⟩

end VibeMath.Research.ArithmeticAdditionOrder
