import Research.PeanoMinusBase
import Research.ClassicalBase
import Research.ConstantBatch

/-!
A fixed formal Lean core with explicit arithmetic axioms.

This is the bounded first deliverable, not a claim about the whole standard
Lean theory. The object environment starts with ClassicalBase.objects and adds
PA-minus's seventeen arithmetic sentences plus Nat.add_one as proof constants.
These are explicit OBJECT-THEORY axioms represented as finite data, not new
axioms of the host Lean development. Their types and fresh names are checked.
Equality and induction are derived from the core's existing Eq and Nat rules.

We deliberately do not change SafeAdmission's standard-axiom policy or claim
these additions were admitted under that policy. Consistency of this specified
object system is the sole hypothesis of the final incompleteness theorem.
-/

open Lean4Lean FFL FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.ArithmeticAxiomCore

open FiniteCertificates Arithmetic.PeanoMinus

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem sentence_header (φ : ArithmeticSentence) :
    (⟨0, LeanSyntax.formula φ⟩ : VConstant).WF (environment ClassicalBase.objects) :=
  ⟨.zero, ClassicalBase.sentence_typed φ⟩

private theorem addOne_header :
    (⟨0, EqualityRules.addOneType⟩ : VConstant).WF (environment ClassicalBase.objects) := by
  have nat := ClassicalBase.arithmetic_signature.nat
  have zero := ClassicalBase.arithmetic_signature.zero
  have succ := ClassicalBase.arithmetic_signature.succ
  have add := ClassicalBase.arithmetic_signature.add
  have eq := ClassicalBase.arithmetic_signature.eq
  exact ⟨_, by beta_type⟩

/-- The single production manifest: names and exact headers of the added axioms. -/
def headers : List ConstantBatch.Entry :=
  [(``Nat.add_one, ⟨0, EqualityRules.addOneType⟩),
    (`VibeMath.ObjectArithmetic.ltTri, ⟨0, LeanSyntax.formula Axiom.ltTri⟩),
    (`VibeMath.ObjectArithmetic.ltTrans, ⟨0, LeanSyntax.formula Axiom.ltTrans⟩),
    (`VibeMath.ObjectArithmetic.ltIrrefl, ⟨0, LeanSyntax.formula Axiom.ltIrrefl⟩),
    (`VibeMath.ObjectArithmetic.distr, ⟨0, LeanSyntax.formula Axiom.distr⟩),
    (`VibeMath.ObjectArithmetic.mulLtMul, ⟨0, LeanSyntax.formula Axiom.mulLtMul⟩),
    (`VibeMath.ObjectArithmetic.mulComm, ⟨0, LeanSyntax.formula Axiom.mulComm⟩),
    (`VibeMath.ObjectArithmetic.mulAssoc, ⟨0, LeanSyntax.formula Axiom.mulAssoc⟩),
    (`VibeMath.ObjectArithmetic.mulOne, ⟨0, LeanSyntax.formula Axiom.mulOne⟩),
    (`VibeMath.ObjectArithmetic.mulZero, ⟨0, LeanSyntax.formula Axiom.mulZero⟩),
    (`VibeMath.ObjectArithmetic.addLtAdd, ⟨0, LeanSyntax.formula Axiom.addLtAdd⟩),
    (`VibeMath.ObjectArithmetic.oneLeOfZeroLt, ⟨0, LeanSyntax.formula Axiom.oneLeOfZeroLt⟩),
    (`VibeMath.ObjectArithmetic.zeroLtOne, ⟨0, LeanSyntax.formula Axiom.zeroLtOne⟩),
    (`VibeMath.ObjectArithmetic.zeroLe, ⟨0, LeanSyntax.formula Axiom.zeroLe⟩),
    (`VibeMath.ObjectArithmetic.addEqOfLt, ⟨0, LeanSyntax.formula Axiom.addEqOfLt⟩),
    (`VibeMath.ObjectArithmetic.addComm, ⟨0, LeanSyntax.formula Axiom.addComm⟩),
    (`VibeMath.ObjectArithmetic.addAssoc, ⟨0, LeanSyntax.formula Axiom.addAssoc⟩),
    (`VibeMath.ObjectArithmetic.addZero, ⟨0, LeanSyntax.formula Axiom.addZero⟩)]

/-- The eighteen additional object-theory axioms, in their original order. -/
def extraAxioms : List VObject := ConstantBatch.objects headers

/-- The same fixed initial environment, built directly from the manifest. -/
def objects : List VObject := extraAxioms ++ ClassicalBase.objects

private theorem headers_typed : ∀ entry ∈ headers,
    entry.2.WF (environment ClassicalBase.objects) := by
  simp [headers, sentence_header, addOne_header]

private theorem valid : environment ClassicalBase.objects ≤ environment objects ∧
    (environment objects).Ordered :=
  ConstantBatch.extend ClassicalBase.objects headers ClassicalBase.base_ordered
    (by decide) (by decide) headers_typed

theorem objects_eq : objects = extraAxioms ++ ClassicalBase.objects := rfl
theorem extra_axioms_count : extraAxioms.length = 18 := rfl

theorem extends_classical : environment ClassicalBase.objects ≤ environment objects :=
  valid.1

theorem ordered : (environment objects).Ordered :=
  valid.2

theorem signature : LeanTyping.Signature (environment objects) :=
  ClassicalBase.arithmetic_signature.mono extends_classical

theorem logic : PropositionalRules.Signature (environment objects) :=
  ClassicalBase.logic.mono extends_classical

private theorem axiom_witness (name : Lean.Name) (type : VExpr)
    (lookup : (environment objects).constants name = some ⟨0, type⟩)
    (levels : type.instL [] = type) : LeanTarget.Provable (environment objects) type := by
  refine ⟨.const name [], ?_⟩
  have h : (environment objects).HasType 0 [] (.const name []) (type.instL []) :=
    VEnv.HasType.const lookup (by simp) rfl
  rwa [levels] at h

/-- Each arithmetic axiom has its explicitly declared proof constant. -/
theorem arithmetic_base : PeanoMinusBase.Proofs (environment objects) where
  addZero := axiom_witness `VibeMath.ObjectArithmetic.addZero _ rfl rfl
  addAssoc := axiom_witness `VibeMath.ObjectArithmetic.addAssoc _ rfl rfl
  addComm := axiom_witness `VibeMath.ObjectArithmetic.addComm _ rfl rfl
  addEqOfLt := axiom_witness `VibeMath.ObjectArithmetic.addEqOfLt _ rfl rfl
  zeroLe := axiom_witness `VibeMath.ObjectArithmetic.zeroLe _ rfl rfl
  zeroLtOne := axiom_witness `VibeMath.ObjectArithmetic.zeroLtOne _ rfl rfl
  oneLeOfZeroLt := axiom_witness `VibeMath.ObjectArithmetic.oneLeOfZeroLt _ rfl rfl
  addLtAdd := axiom_witness `VibeMath.ObjectArithmetic.addLtAdd _ rfl rfl
  mulZero := axiom_witness `VibeMath.ObjectArithmetic.mulZero _ rfl rfl
  mulOne := axiom_witness `VibeMath.ObjectArithmetic.mulOne _ rfl rfl
  mulAssoc := axiom_witness `VibeMath.ObjectArithmetic.mulAssoc _ rfl rfl
  mulComm := axiom_witness `VibeMath.ObjectArithmetic.mulComm _ rfl rfl
  mulLtMul := axiom_witness `VibeMath.ObjectArithmetic.mulLtMul _ rfl rfl
  distr := axiom_witness `VibeMath.ObjectArithmetic.distr _ rfl rfl
  ltIrrefl := axiom_witness `VibeMath.ObjectArithmetic.ltIrrefl _ rfl rfl
  ltTrans := axiom_witness `VibeMath.ObjectArithmetic.ltTrans _ rfl rfl
  ltTri := axiom_witness `VibeMath.ObjectArithmetic.ltTri _ rfl rfl

/-- Named logical, equality, and induction capabilities of the fixed environment. -/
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

/-- All IΣ₁ axiom instances are consequences of this fixed object environment. -/
theorem arithmetic (φ : ArithmeticSentence) (hφ : φ ∈ 𝗜𝚺₁) :
    LeanTarget.Provable (environment objects) (LeanSyntax.formula φ) :=
  arithmetic_base.isigma_one interface φ hφ

/-- Every obligation is supplied for a concrete environment; this is not an extra hypothesis. -/
def obligations : LeanTarget.Obligations (environment objects) where
  toLogicalInterface := interface.toLogicalInterface
  certificates := ArithmeticCertificateInstance.certificates objects
  arithmetic := arithmetic

/-- Provability means an actual closed term in the specified core typing judgment. -/
def Provable (p : VExpr) : Prop := LeanTarget.Provable (environment objects) p

/-- The specified fixed core cannot prove the translated false proposition. This is an assumption of
the incompleteness result, not a proved property of the core. -/
def Consistent : Prop := ¬ Provable LeanSyntax.falseExpr

/-- Completed conditional incompleteness for the fixed core with explicit arithmetic axioms.
The conclusion includes well-typedness, ruling out independence from malformed syntax. -/
theorem independent_arithmetic (consistent : Consistent) :
    ∃ φ : ArithmeticSentence,
      (environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ Provable (LeanSyntax.formula φ) ∧
      ¬ Provable (LeanSyntax.notExpr (LeanSyntax.formula φ)) :=
  LeanTarget.independent_arithmetic_of_obligations obligations consistent

theorem incomplete (consistent : Consistent) : (LeanTarget.system (environment objects)).Incomplete := by
  obtain ⟨φ, _, hp, hn⟩ := independent_arithmetic consistent
  exact ⟨LeanSyntax.formula φ, hp, hn⟩

#print axioms independent_arithmetic
#print axioms incomplete

end VibeMath.Research.ArithmeticAxiomCore
