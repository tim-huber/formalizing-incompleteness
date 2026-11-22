import Research.ArithmeticMultiplicationLaws

/-! Strict multiplication monotonicity for a positive factor. The proof first
handles successor factors by induction, then eliminates the impossible zero
case. Classical normalization supplies the seventeenth PA-minus witness. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticMultiplicationOrder

open NativeDeclarationData BetaTyping
open ArithmeticIrreflexivity (cast_back)
open ArithmeticMultiplicationRecursion (multiplication_successor)
open ArithmeticMultiplicationOne (multiplication_one)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/-- Strict inequalities in both summands give a strict inequality between sums. -/
theorem strict_sum (x y u v : Nat) (hxy : Nat.lt x y) (huv : Nat.lt u v) :
    Nat.lt (Nat.add x u) (Nat.add y v) :=
  ArithmeticTransitivity.strict_trans (Nat.add x u) (Nat.add y u) (Nat.add y v)
    (ArithmeticAdditionOrder.strict_add x y u hxy)
    (cast_back (fun a => Nat.lt a (Nat.add y v)) (Nat.add y u) (Nat.add u y)
      (ArithmeticAdditionLaws.commutativity y u)
      (cast_back (fun b => Nat.lt (Nat.add u y) b) (Nat.add y v) (Nat.add v y)
        (ArithmeticAdditionLaws.commutativity y v) (ArithmeticAdditionOrder.strict_add u v y huv)))

/-- Multiplication by a successor factor preserves a strict inequality. -/
theorem successor_product (x y n : Nat) (hxy : Nat.lt x y) :
    Nat.lt (Nat.mul x (Nat.succ n)) (Nat.mul y (Nat.succ n)) :=
  @Nat.rec (fun n => Nat.lt (Nat.mul x (Nat.succ n)) (Nat.mul y (Nat.succ n)))
    (cast_back (fun a => Nat.lt a (Nat.mul y (Nat.succ Nat.zero)))
      (Nat.mul x (Nat.succ Nat.zero)) x (multiplication_one x)
      (cast_back (fun b => Nat.lt x b) (Nat.mul y (Nat.succ Nat.zero)) y (multiplication_one y) hxy))
    (fun n ih => cast_back (fun a => Nat.lt a (Nat.mul y (Nat.succ (Nat.succ n))))
      (Nat.mul x (Nat.succ (Nat.succ n))) (Nat.add (Nat.mul x (Nat.succ n)) x)
      (multiplication_successor x (Nat.succ n))
      (cast_back (fun b => Nat.lt (Nat.add (Nat.mul x (Nat.succ n)) x) b)
        (Nat.mul y (Nat.succ (Nat.succ n))) (Nat.add (Nat.mul y (Nat.succ n)) y)
        (multiplication_successor y (Nat.succ n))
        (strict_sum (Nat.mul x (Nat.succ n)) (Nat.mul y (Nat.succ n)) x y ih hxy))) n

/-- Positivity rules out the zero factor; the successor case uses the preceding induction. -/
theorem positive_product (x y z : Nat) (hxy : Nat.lt x y) (hz : Nat.lt Nat.zero z) :
    Nat.lt (Nat.mul x z) (Nat.mul y z) :=
  @Nat.rec (fun z => Nat.lt Nat.zero z → Nat.lt (Nat.mul x z) (Nat.mul y z))
    (fun h0 => @False.elim (Nat.lt (Nat.mul x Nat.zero) (Nat.mul y Nat.zero))
      (ArithmeticIrreflexivity.irreflexivity Nat.zero h0))
    (fun n _ _ => successor_product x y n hxy) z hz

/-- Normalize the two hypotheses to the source arithmetic's disjunctive form. -/
theorem positive_product_nnf (x y z : Nat) :
    ((Nat.lt x y → False) ∨ (Nat.lt Nat.zero z → False)) ∨ Nat.lt (Nat.mul x z) (Nat.mul y z) :=
  ArithmeticTransitivity.implication_nnf (Nat.lt x y) (Nat.lt Nat.zero z)
    (Nat.lt (Nat.mul x z) (Nat.mul y z)) (positive_product x y z)
    (Classical.em (Nat.lt x y)) (Classical.em (Nat.lt Nat.zero z))

/-- Exported strict-sum proof. -/
def sumProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationOrder.strict_sum
/-- Exported positive successor-factor proof. -/
def successorProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationOrder.successor_product
/-- Exported implication for arbitrary positive factors. -/
def positiveProof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationOrder.positive_product
/-- Exported witness in the exact arithmetic normal form. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationOrder.positive_product_nnf

theorem witness_type : witness.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulLtMul := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (mulLookup : env.constants ``Nat.mul = some NatMulDefinition.multiplication.toVConstant)
    (falseLookup : env.constants ``False = some LogicalAdmission.falseConstant)
    (falseElimLookup : env.constants ``False.elim = some LogicalDefinitions.falseElim.toVConstant)
    (orLookup : env.constants ``Or = some LogicalAdmission.orConstant)
    (castLookup : env.constants ArithmeticIrreflexivity.castBack.name = some ArithmeticIrreflexivity.castBack.toVConstant)
    (transLookup : env.constants ArithmeticTransitivity.strictTransitivity.name = some ArithmeticTransitivity.strictTransitivity.toVConstant)
    (addOrderLookup : env.constants ArithmeticAdditionOrder.implication.name = some ArithmeticAdditionOrder.implication.toVConstant)
    (addCommLookup : env.constants ArithmeticAdditionLaws.commutative.name = some ArithmeticAdditionLaws.commutative.toVConstant)
    (mulSuccLookup : env.constants ArithmeticMultiplicationRecursion.successorProof.name = some ArithmeticMultiplicationRecursion.successorProof.toVConstant)
    (mulOneLookup : env.constants ArithmeticMultiplicationOne.witness.name = some ArithmeticMultiplicationOne.witness.toVConstant)
    (irreflLookup : env.constants ArithmeticIrreflexivity.witness.name = some ArithmeticIrreflexivity.witness.toVConstant)
    (nnfLookup : env.constants ArithmeticTransitivity.implicationNNF.name = some ArithmeticTransitivity.implicationNNF.toVConstant)
    (sumLookup : env.constants sumProof.name = some sumProof.toVConstant)
    (successorLookup : env.constants successorProof.name = some successorProof.toVConstant)
    (positiveLookup : env.constants positiveProof.name = some positiveProof.toVConstant)

include natLookup ltLookup addLookup in
theorem sumProof_header : sumProof.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup succLookup ltLookup mulLookup in
theorem successorProof_header : successorProof.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup ltLookup mulLookup in
theorem positiveProof_header : positiveProof.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup ltLookup mulLookup falseLookup orLookup in
theorem witness_header : witness.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup ltLookup addLookup castLookup transLookup addOrderLookup addCommLookup in
theorem sumProof_body : env.HasType sumProof.uvars [] sumProof.value sumProof.type := by beta_type

include natLookup zeroLookup succLookup recLookup ltLookup mulLookup addLookup castLookup
    mulSuccLookup mulOneLookup sumLookup in
theorem successorProof_body : env.HasType successorProof.uvars [] successorProof.value successorProof.type := by beta_type

include natLookup zeroLookup succLookup recLookup ltLookup mulLookup falseElimLookup
    irreflLookup successorLookup in
theorem positiveProof_body : env.HasType positiveProof.uvars [] positiveProof.value positiveProof.type := by beta_type

include natLookup zeroLookup ltLookup mulLookup positiveLookup nnfLookup in
theorem witness_body (S : PropositionalRules.Signature env) :
    env.HasType witness.uvars [] witness.value witness.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type)
    (VEnv.HasType.lam (by beta_type) ?_))
  let number := NatOrderProofs.number
  let p := NatOrderProofs.lt (.bvar 2) (.bvar 1)
  let q := NatOrderProofs.lt (.const ``Nat.zero []) (.bvar 0)
  let r := NatOrderProofs.lt (NatMulReduction.multiplication (.bvar 2) (.bvar 0))
    (NatMulReduction.multiplication (.bvar 1) (.bvar 0))
  have hc : env.HasType 0 [number, number, number] (.const ArithmeticTransitivity.implicationNNF.name [])
      (ArithmeticTransitivity.implicationNNF.type.instL []) := by beta_type
  have hp := VEnv.HasType.app (a := p) hc (by beta_type)
  have hq := VEnv.HasType.app (a := q) hp (by beta_type)
  have hr := VEnv.HasType.app (a := r) hq (by beta_type)
  have hf := VEnv.HasType.app
    (a := .app (.app (.app (.const positiveProof.name []) (.bvar 2)) (.bvar 1)) (.bvar 0))
    hr (by beta_type)
  have hem := VEnv.HasType.app hf (S.excluded_middle (p := p) (by beta_type))
  exact VEnv.HasType.app hem (S.excluded_middle (p := q) (by beta_type))

/-- Admit `sumProof` only after checking its header and complete proof body. -/
def sumObjects : List VObject := OpaqueAdmission.output ArithmeticMultiplicationLaws.objects sumProof

theorem sumProof_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticMultiplicationLaws.objects)
    (.opaque sumProof) (FiniteCertificates.environment sumObjects) :=
  OpaqueAdmission.step _ _ (by apply sumProof_header <;> rfl) (by apply sumProof_body <;> rfl) rfl

/-- Admit `successorProof` only after checking its header and complete proof body. -/
def successorObjects : List VObject := OpaqueAdmission.output sumObjects successorProof

theorem successorProof_step : SafeAdmission.Step (FiniteCertificates.environment sumObjects)
    (.opaque successorProof) (FiniteCertificates.environment successorObjects) :=
  OpaqueAdmission.step _ _ (by apply successorProof_header <;> rfl) (by apply successorProof_body <;> rfl) rfl

/-- Admit `positiveProof` only after checking its header and complete proof body. -/
def positiveObjects : List VObject := OpaqueAdmission.output successorObjects positiveProof

theorem positiveProof_step : SafeAdmission.Step (FiniteCertificates.environment successorObjects)
    (.opaque positiveProof) (FiniteCertificates.environment positiveObjects) :=
  OpaqueAdmission.step _ _ (by apply positiveProof_header <;> rfl) (by apply positiveProof_body <;> rfl) rfl

/-- Admit `witness` only after checking its header and complete proof body. -/
def objects : List VObject := OpaqueAdmission.output positiveObjects witness

private theorem logic : PropositionalRules.Signature (FiniteCertificates.environment positiveObjects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

theorem witness_step : SafeAdmission.Step (FiniteCertificates.environment positiveObjects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (by apply witness_header <;> rfl) (by apply witness_body (S := logic) <;> rfl) rfl

/-- The complete positive-factor argument is a body-checked declaration history. -/
theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticMultiplicationLaws.objects)
    [.opaque sumProof, .opaque successorProof, .opaque positiveProof, .opaque witness]
    (FiniteCertificates.environment objects) :=
  .cons sumProof_step (.cons successorProof_step (.cons positiveProof_step (.cons witness_step .nil)))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticMultiplicationLaws.base_ordered

/-- The seventeenth arithmetic witness has exactly Foundation's translated type. -/
theorem mulLtMul : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulLtMul) := by
  refine ⟨.const witness.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const witness.name [])
      (witness.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← witness_type]
  simpa [witness, VExpr.instL, VLevel.inst] using hc

/-- Preserve all sixteen earlier arithmetic witnesses. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticMultiplicationLaws.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono history.monotone⟩

end VibeMath.Research.ArithmeticMultiplicationOrder
