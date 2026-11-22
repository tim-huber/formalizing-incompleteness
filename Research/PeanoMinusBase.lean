import Research.ArithmeticInterface
import Research.EqualityAxioms
import Research.ArithmeticStrength

/-!
The remaining arithmetic base consists of seventeen explicit sentences.
Equality and the entire induction schema are derived, not fields of this record.
A value of this record for the standard admitted environment is still required.
-/

open FFL FFL.FirstOrder Lean4Lean
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.PeanoMinusBase

open Arithmetic.PeanoMinus

/-- Target proofs of each of the seventeen translated PA-minus axioms; the bundle records arithmetic
strength without assuming target consistency. -/
structure Proofs (env : VEnv) : Prop where
  addZero : LeanTarget.Provable env (LeanSyntax.formula Axiom.addZero)
  addAssoc : LeanTarget.Provable env (LeanSyntax.formula Axiom.addAssoc)
  addComm : LeanTarget.Provable env (LeanSyntax.formula Axiom.addComm)
  addEqOfLt : LeanTarget.Provable env (LeanSyntax.formula Axiom.addEqOfLt)
  zeroLe : LeanTarget.Provable env (LeanSyntax.formula Axiom.zeroLe)
  zeroLtOne : LeanTarget.Provable env (LeanSyntax.formula Axiom.zeroLtOne)
  oneLeOfZeroLt : LeanTarget.Provable env (LeanSyntax.formula Axiom.oneLeOfZeroLt)
  addLtAdd : LeanTarget.Provable env (LeanSyntax.formula Axiom.addLtAdd)
  mulZero : LeanTarget.Provable env (LeanSyntax.formula Axiom.mulZero)
  mulOne : LeanTarget.Provable env (LeanSyntax.formula Axiom.mulOne)
  mulAssoc : LeanTarget.Provable env (LeanSyntax.formula Axiom.mulAssoc)
  mulComm : LeanTarget.Provable env (LeanSyntax.formula Axiom.mulComm)
  mulLtMul : LeanTarget.Provable env (LeanSyntax.formula Axiom.mulLtMul)
  distr : LeanTarget.Provable env (LeanSyntax.formula Axiom.distr)
  ltIrrefl : LeanTarget.Provable env (LeanSyntax.formula Axiom.ltIrrefl)
  ltTrans : LeanTarget.Provable env (LeanSyntax.formula Axiom.ltTrans)
  ltTri : LeanTarget.Provable env (LeanSyntax.formula Axiom.ltTri)

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, ExistentialRules.existsIntroType⟩)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, EqualityRules.eqNdrecType⟩)
    (reflType : env.constants ``Eq.refl = some ⟨1, EqualityRules.eqReflType⟩)

include ordered A S introType ndrec reflType in
theorem proves_base (P : Proofs env) (φ : ArithmeticSentence) (hφ : φ ∈ 𝗣𝗔⁻) :
    LeanTarget.Provable env (LeanSyntax.formula φ) := by
  cases hφ with
  | equal φ h => exact EqualityAxioms.proves_equality ordered A S introType ndrec reflType φ h
  | addZero => exact P.addZero
  | addAssoc => exact P.addAssoc
  | addComm => exact P.addComm
  | addEqOfLt => exact P.addEqOfLt
  | zeroLe => exact P.zeroLe
  | zeroLtOne => exact P.zeroLtOne
  | oneLeOfZeroLt => exact P.oneLeOfZeroLt
  | addLtAdd => exact P.addLtAdd
  | mulZero => exact P.mulZero
  | mulOne => exact P.mulOne
  | mulAssoc => exact P.mulAssoc
  | mulComm => exact P.mulComm
  | mulLtMul => exact P.mulLtMul
  | distr => exact P.distr
  | ltIrrefl => exact P.ltIrrefl
  | ltTrans => exact P.ltTrans
  | ltTri => exact P.ltTri

include ordered A S introType ndrec reflType in
theorem proves_isigma_one
    (elimType : env.constants ``Exists.elim = some ⟨1, ExistentialRules.existsElimType⟩)
    (addOne : env.constants ``Nat.add_one = some ⟨0, EqualityRules.addOneType⟩)
    (recursor : env.constants ``Nat.rec = some ⟨1, Induction.natRecType⟩)
    (P : Proofs env) (φ : ArithmeticSentence) (hφ : φ ∈ 𝗜𝚺₁) :
    LeanTarget.Provable env (LeanSyntax.formula φ) :=
  ArithmeticStrength.isigma_one ordered A S introType elimType ndrec addOne recursor
    (proves_base ordered A S introType ndrec reflType P) φ hφ

/-- Bundled entry point: the finite witnesses and named core capabilities suffice. -/
theorem Proofs.isigma_one {env : VEnv} (P : Proofs env) (C : ArithmeticInterface env)
    (φ : ArithmeticSentence) (hφ : φ ∈ 𝗜𝚺₁) :
    LeanTarget.Provable env (LeanSyntax.formula φ) :=
  proves_isigma_one C.ordered C.signature C.logic C.existsIntro C.eqRec C.eqRefl
    C.existsElim C.addOne C.recursor P φ hφ

end VibeMath.Research.PeanoMinusBase
