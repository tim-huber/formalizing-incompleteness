import Research.AdditionInduction
import Research.SourceValuations
import Foundation.FirstOrder.Arithmetic.Schemata

/-! Arithmetic induction in Foundation's actual negation-normal-form syntax. -/

open FFL FFL.FirstOrder FFL.FirstOrder.Rewriting Lean4Lean

namespace VibeMath.Research.InductionFormula

open LeanSyntax LeanTyping LeanTyping.Signature PropositionalRules ContextualLogic
open QuantifiedLogic PropositionalNegation ImplicationTranslation ExistentialRules
open InductionAxiom EqualityRules AdditionInduction
open Induction (zeroExpr succExpr natRecType)

/-- Change the distinguished argument while retaining every outer parameter. -/
def replace {n : Nat} (p : Semisentence ℒₒᵣ (n + 1))
    (t : Semiterm ℒₒᵣ Empty (n + 1)) : Semisentence ℒₒᵣ (n + 1) :=
  instantiate (Rew.bShift.q ▹ p) t

theorem formula_insert {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) :
    formula (Rew.bShift.q ▹ p) = insert (formula p) := by
  have h := formula_bShift (.all p)
  exact (VExpr.forallE.inj h).2

theorem formula_replace {n : Nat} (p : Semisentence ℒₒᵣ (n + 1))
    (t : Semiterm ℒₒᵣ Empty (n + 1)) :
    formula (replace p t) = (insert (formula p)).inst (term t) := by
  rw [replace, formula_instantiate, formula_insert]

/-- Replace the induction variable by its arithmetic successor `x + 1`, preserving other parameters. -/
def next {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) : Semisentence ℒₒᵣ (n + 1) :=
  replace p (.func .add ![.bvar 0, .func .one ![]])

/-- Instantiate the induction variable with arithmetic zero and remove that variable from the
context. -/
def base {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) : Semisentence ℒₒᵣ n :=
  instantiate p (.func .zero ![])

/-- The universal step premise in negation-normal form: `∀ x, ¬p(x) ∨ p(x + 1)`. -/
def step {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) : Semisentence ℒₒᵣ n :=
  .all (.or (∼p) (next p))

/-- The induction axiom in negation-normal form: failure of the base or step, or the universal
conclusion. -/
def inductionFormula {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) : Semisentence ℒₒᵣ n :=
  .or (∼base p) (.or (∼step p) (.all p))

@[simp] theorem formula_base {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) :
    formula (base p) = (formula p).inst zeroExpr := formula_instantiate _ _

@[simp] theorem formula_next {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) :
    formula (next p) = additionBody (formula p) := formula_replace _ _

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    (addOne : env.constants ``Nat.add_one = some ⟨0, addOneType⟩)
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)

include ordered A S introType elimType ndrec addOne recursor in
/-- An actual core proof of each NNF induction formula, with arbitrary number parameters. -/
theorem proves_axiom {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) :
    Derives env (natContext n) (formula (inductionFormula p)) := by
  have hp := A.formula_typed p
  have hn := A.formula_typed (next p)
  have hstep : Derives env (natContext n)
      (arrow (formula (step p)) (all (arrow (formula p) (formula (next p))))) :=
    all_map ordered A (A.formula_typed (.or (∼p) (next p)))
      (to_native_internal ordered A S elimType p (next p))
  have hinner := imp_trans ordered
    (ClassicalRules.arrow_typed ordered
      (all_typed A (ClassicalRules.arrow_typed ordered hp hn)) (A.formula_typed (.all p)))
    (arrow_map ordered (all_typed A (ClassicalRules.arrow_typed ordered hp hn))
      (A.formula_typed (.all p)) (A.formula_typed (step p)) hstep
      (imp_refl (A.formula_typed (.all p))))
    (from_native_internal ordered A S introType (step p) (.all p))
  have hnative : Derives env (natContext n)
      (arrow (formula (base p))
        (arrow (all (arrow (formula p) (formula (next p)))) (formula (.all p)))) := by
    simpa [formula, all, natContext] using addition_axiom ordered A ndrec addOne recursor hp
  exact from_native ordered A S introType (base p) (.or (∼step p) (.all p))
    ((arrow_map ordered (A.formula_typed (base p))
      (ClassicalRules.arrow_typed ordered
        (all_typed A (ClassicalRules.arrow_typed ordered hp hn)) (A.formula_typed (.all p)))
      (A.formula_typed (base p)) (imp_refl (A.formula_typed (base p))) hinner).imp_elim hnative)

end VibeMath.Research.InductionFormula
