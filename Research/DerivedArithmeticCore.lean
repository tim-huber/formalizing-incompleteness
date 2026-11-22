import Research.ArithmeticMultiplicationOrder
import Research.PeanoMinusBase

/-! Conditional incompleteness of the concrete core with derived arithmetic.
All seventeen PA-minus witnesses and the successor/addition bridge are supplied
by checked proof bodies over the admitted classical base. No extra object-level
arithmetic axiom is added. This remains a specified core, not a correspondence
theorem for all declarations accepted by the running Lean kernel. -/

open Lean4Lean FFL FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.DerivedArithmeticCore

open FiniteCertificates NativeDeclarationData BetaTyping

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The actual finite environment after all checked arithmetic declarations. -/
def objects : List VObject := ArithmeticMultiplicationOrder.objects

theorem ordered : (environment objects).Ordered := ArithmeticMultiplicationOrder.base_ordered

/-- Every arithmetic syntax constant has its required checked header. -/
theorem signature : LeanTyping.Signature (environment objects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The previously admitted classical logic remains available. -/
theorem logic : PropositionalRules.Signature (environment objects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- All named capabilities needed to derive equality and induction are now supplied. -/
theorem interface : ArithmeticInterface (environment objects) where
  ordered := ordered
  signature := signature
  logic := logic
  existsIntro := rfl
  existsElim := rfl
  eqRec := rfl
  eqRefl := rfl
  addOne := rfl
  recursor := rfl

private theorem constant_witness (d : VDefVal) (φ : ArithmeticSentence)
    (lookup : (environment objects).constants d.name = some ⟨0, d.type⟩)
    (typeEq : d.type.instL [] = LeanSyntax.formula φ) :
    LeanTarget.Provable (environment objects) (LeanSyntax.formula φ) := by
  refine ⟨.const d.name [], ?_⟩
  rw [← typeEq]
  exact VEnv.HasType.const (ci := ⟨0, d.type⟩) lookup (by simp) rfl

private theorem zero_lt_one : LeanTarget.Provable (environment objects)
    (LeanSyntax.formula Arithmetic.PeanoMinus.Axiom.zeroLtOne) := by
  have zeroLookup : (environment objects).constants ``Nat.zero = some NatAdmission.zeroConstant := rfl
  have positivityLookup : (environment objects).constants ArithmeticOrderBase.positivity.name =
      some ArithmeticOrderBase.positivity.toVConstant := rfl
  exact ⟨vexpr(VibeMath.Research.ArithmeticOrderBase.zero_lt_succ Nat.zero), by beta_type⟩

/-- The entire finite arithmetic base is proved, with no arithmetic witness left as a hypothesis. -/
theorem arithmetic_base : PeanoMinusBase.Proofs (environment objects) where
  addZero := constant_witness ArithmeticAdditionZero.witness _ rfl rfl
  addAssoc := constant_witness ArithmeticAdditionLaws.associative _ rfl rfl
  addComm := constant_witness ArithmeticAdditionLaws.commutative _ rfl rfl
  addEqOfLt := constant_witness ArithmeticAdditionExistence.witness _ rfl rfl
  zeroLe := constant_witness ArithmeticOrderBase.zeroLeProof _ rfl rfl
  zeroLtOne := zero_lt_one
  oneLeOfZeroLt := constant_witness ArithmeticPositiveOne.normalized _ rfl rfl
  addLtAdd := constant_witness ArithmeticAdditionOrder.witness _ rfl rfl
  mulZero := constant_witness ArithmeticMultiplicationRecursion.zeroProof _ rfl rfl
  mulOne := constant_witness ArithmeticMultiplicationOne.witness _ rfl rfl
  mulAssoc := constant_witness ArithmeticMultiplicationLaws.associative _ rfl rfl
  mulComm := constant_witness ArithmeticMultiplicationLaws.commutative _ rfl rfl
  mulLtMul := constant_witness ArithmeticMultiplicationOrder.witness _ rfl rfl
  distr := constant_witness ArithmeticMultiplicationLaws.distributive _ rfl rfl
  ltIrrefl := constant_witness ArithmeticIrreflexivity.witness _ rfl rfl
  ltTrans := constant_witness ArithmeticTransitivity.transitivityNNF _ rfl rfl
  ltTri := constant_witness ArithmeticTrichotomy.comparison _ rfl rfl

/-- Equality and every required induction instance follow from the checked primitives. -/
theorem arithmetic (φ : ArithmeticSentence) (hφ : φ ∈ 𝗜𝚺₁) :
    LeanTarget.Provable (environment objects) (LeanSyntax.formula φ) :=
  arithmetic_base.isigma_one interface φ hφ

/-- Proof enumeration, arithmetic strength, and logic are all constructed for this concrete core. -/
def obligations : LeanTarget.Obligations (environment objects) where
  toLogicalInterface := interface.toLogicalInterface
  certificates := ArithmeticCertificateInstance.certificates objects
  arithmetic := arithmetic

/-- Actual closed-term provability in the specified core typing relation. -/
def Provable (p : VExpr) : Prop := LeanTarget.Provable (environment objects) p

/-- Consistency of this target remains the mathematical hypothesis of incompleteness. -/
def Consistent : Prop := ¬ Provable LeanSyntax.falseExpr

/-- The concrete core with derived arithmetic is incomplete if it is consistent. -/
theorem independent_arithmetic (consistent : Consistent) :
    ∃ φ : ArithmeticSentence,
      (environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable (LeanSyntax.formula φ) ∧
      ¬ Provable (LeanSyntax.notExpr (LeanSyntax.formula φ)) :=
  LeanTarget.independent_arithmetic_of_obligations obligations consistent

/-- The specified core cannot decide every proposition if it is consistent. -/
theorem incomplete (consistent : Consistent) :
    (LeanTarget.system (environment objects)).Incomplete := by
  obtain ⟨φ, _, hp, hn⟩ := independent_arithmetic consistent
  exact ⟨LeanSyntax.formula φ, hp, hn⟩

end VibeMath.Research.DerivedArithmeticCore
