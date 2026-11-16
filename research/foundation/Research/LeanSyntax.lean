import Foundation.FirstOrder.Arithmetic.Basic
import Lean4Lean.Theory.Typing.Basic

/-!
# Arithmetic syntax in Lean4Lean's core expressions

This is a total translation of Foundation's arithmetic sentences into the
actual `VExpr` datatype from Lean4Lean, not a second toy Lean datatype.
The theorems here establish binding/scope correctness. They do not yet
establish typing or proof preservation in a fixed Lean4Lean environment.

Foundation uses negation normal form: negating a quantified formula exchanges
forall and exists. Consequently translating its negation is NOT definitionally
the same as forming `translatedFormula → False`; the bridge must prove that
these are compatible at the level of provability.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.LeanSyntax

/-- The core constant `Nat` with no universe arguments. -/
def natType : VExpr := .const ``Nat []
/-- The core constant `False` with no universe arguments. -/
def falseExpr : VExpr := .const ``False []
/-- The core constant `True` with no universe arguments. -/
def trueExpr : VExpr := .const ``True []
/-- Object-level negation as a function from the proposition to falsehood. -/
def notExpr (p : VExpr) : VExpr := .forallE p falseExpr
/-- Apply a constant with no universe parameters to two explicit expression arguments. -/
def binary (name : Lean.Name) (a b : VExpr) : VExpr :=
  .app (.app (.const name []) a) b

/-- Both syntax libraries use zero for the most recently bound variable. -/
def term {n : Nat} : Semiterm ℒₒᵣ Empty n → VExpr
  | .bvar i => .bvar i.val
  | .fvar impossible => nomatch impossible
  | .func .zero _ => .const ``Nat.zero []
  | .func .one _ => .app (.const ``Nat.succ []) (.const ``Nat.zero [])
  | .func .add args => binary ``Nat.add (term (args 0)) (term (args 1))
  | .func .mul args => binary ``Nat.mul (term (args 0)) (term (args 1))

/-- Translate arithmetic equality and strict order into their core natural-number predicates. -/
def relation {arity n : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) : VExpr :=
  match r with
  | .eq => .app (.app (.app (.const ``Eq [.succ .zero]) natType)
      (term (args 0))) (term (args 1))
  | .lt => binary ``Nat.lt (term (args 0)) (term (args 1))

/-- Translate negation-normal arithmetic formulas into core propositions, preserving the order of
bound natural-number variables. -/
def formula {n : Nat} : Semisentence ℒₒᵣ n → VExpr
  | .verum => trueExpr
  | .falsum => falseExpr
  | .rel r args => relation r args
  | .nrel r args => notExpr (relation r args)
  | .and p q => binary ``And (formula p) (formula q)
  | .or p q => binary ``Or (formula p) (formula q)
  | .all p => .forallE natType (formula p)
  | .exs p => .app (.app (.const ``Exists [.succ .zero]) natType)
      (.lam natType (formula p))

theorem term_scoped {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    (term t).ClosedN n := by
  induction t with
  | bvar i => exact i.isLt
  | fvar impossible => nomatch impossible
  | func f args ih =>
    cases f <;> simp_all [term, binary, VExpr.ClosedN]

theorem relation_scoped {arity n : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) :
    (relation r args).ClosedN n := by
  cases r <;> simp [relation, binary, natType, VExpr.ClosedN, term_scoped]

theorem formula_scoped {n : Nat} (p : Semisentence ℒₒᵣ n) :
    (formula p).ClosedN n := by
  induction p with
  | verum => trivial
  | falsum => trivial
  | rel r args => exact relation_scoped r args
  | nrel r args => exact ⟨relation_scoped r args, trivial⟩
  | and p q ihp ihq => exact ⟨⟨trivial, ihp⟩, ihq⟩
  | or p q ihp ihq => exact ⟨⟨trivial, ihp⟩, ihq⟩
  | all p ih => exact ⟨trivial, ih⟩
  | exs p ih => exact ⟨⟨trivial, trivial⟩, trivial, ih⟩

theorem sentence_closed (p : ArithmeticSentence) : (formula p).Closed :=
  formula_scoped p

theorem falsum_preserved : formula (⊥ : ArithmeticSentence) = falseExpr := rfl

#print axioms sentence_closed

end VibeMath.Research.LeanSyntax
