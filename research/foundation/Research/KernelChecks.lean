import Research.Induction
import Research.ParameterizedInduction
import Research.ExistentialRules
import Research.ClassicalRules
import Research.DeclarationPolicy
import Research.EqualityRules

/-!
# Checks against the running Lean kernel

The elaborator below converts the output of our arithmetic translation to
native Lean expressions. Each named theorem is checked by Lean's kernel,
including its generated proposition. These are regression checks of concrete
examples, not a proof of general correspondence with the running kernel.
No native computation is used to certify a proposition as true.
-/

open FFL FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.KernelChecks

/-- Decode core universes into native Lean universes, naming numerical parameters `u.i`. -/
def nativeLevel : VLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (nativeLevel u)
  | .max u v => .max (nativeLevel u) (nativeLevel v)
  | .imax u v => .imax (nativeLevel u) (nativeLevel v)
  | .param i => .param (.num `u i)

/-- Decode core expressions into native Lean syntax, preserving de Bruijn indices and using default
binder annotations for native checking. -/
def nativeExpr : VExpr → Lean.Expr
  | .bvar i => .bvar i
  | .sort u => .sort (nativeLevel u)
  | .const name levels => .const name (levels.map nativeLevel)
  | .app f a => .app (nativeExpr f) (nativeExpr a)
  | .lam ty body => .lam `x (nativeExpr ty) (nativeExpr body) .default
  | .forallE ty body => .forallE `x (nativeExpr ty) (nativeExpr body) .default

/- Compare the finite signature and Nat.rec with the constants in the running Lean.
This is a build-time integration check; it does not supply the object-theory
environment or prove its declaration history well formed. -/
run_elab do
  let entries : List (Lean.Name × Nat × VExpr) := [
    (``Nat, 0, .sort (.succ .zero)),
    (``Nat.zero, 0, LeanSyntax.natType),
    (``Nat.succ, 0, LeanTyping.unaryNat),
    (``Nat.add, 0, LeanTyping.binaryNat),
    (``Nat.mul, 0, LeanTyping.binaryNat),
    (``Eq, 1, LeanTyping.eqType),
    (``Nat.lt, 0, LeanTyping.binaryRelation),
    (``True, 0, LeanTyping.propType),
    (``False, 0, LeanTyping.propType),
    (``And, 0, LeanTyping.binaryConnective),
    (``Or, 0, LeanTyping.binaryConnective),
    (``Exists, 1, LeanTyping.existsType),
    (``Nat.rec, 1, Induction.natRecType),
    (``Eq.refl, 1, EqualityRules.eqReflType),
    (``Eq.ndrec, 2, EqualityRules.eqNdrecType),
    (``Nat.add_one, 0, EqualityRules.addOneType),
    (``Exists.intro, 1, ExistentialRules.existsIntroType),
    (``Exists.elim, 1, ExistentialRules.existsElimType),
    (``True.intro, 0, LeanSyntax.trueExpr),
    (``False.elim, 1, PropositionalRules.falseElimType),
    (``And.intro, 0, PropositionalRules.andIntroType),
    (``And.left, 0, PropositionalRules.andLeftType),
    (``And.right, 0, PropositionalRules.andRightType),
    (``Or.inl, 0, PropositionalRules.orLeftType),
    (``Or.inr, 0, PropositionalRules.orRightType),
    (``Or.elim, 0, PropositionalRules.orElimType),
    (``Classical.em, 0, PropositionalRules.excludedMiddleType),
    (``Not, 0, PropositionalRules.negationType),
    (``propext, 0, DeclarationPolicy.propExtType),
    (``Classical.choice, 1, DeclarationPolicy.choiceType),
    (``Quot.sound, 1, DeclarationPolicy.quotSoundType)]
  for (name, universes, expected) in entries do
    let info ← Lean.getConstInfo name
    unless info.levelParams.length == universes do
      throwError "Universe count differs for {name}"
    let levels := (List.range universes).map (fun i => Lean.Level.param (.num `u i))
    let actual := info.type.instantiateLevelParams info.levelParams levels
    unless ← Lean.Meta.isDefEq actual (nativeExpr expected) do
      throwError "Signature type differs for {name}: {actual}"

/-- Evaluate the syntax-building program during elaboration; the generated
expression is then checked normally as part of the theorem's type. -/
elab "arithmetic% " t:term : term => do
  let φ ← unsafe Lean.Elab.Term.evalTerm ArithmeticSentence
    (Lean.mkConst ``ArithmeticSentence) t
  return nativeExpr (LeanSyntax.formula φ)

/-- Emit a core expression as a native term. The kernel still checks the
emitted proof against the theorem's independently stated expected type. -/
elab "coreExpression% " t:term : term => do
  let e ← unsafe Lean.Elab.Term.evalTerm VExpr (Lean.mkConst ``VExpr) t
  return nativeExpr e

/-- Arithmetic fixture asserting that every number has a successor witness expressed with addition
by one. -/
def successorWitness : ArithmeticSentence :=
  .all (.exs (.rel .eq ![.bvar 0, .func .add ![.bvar 1, .func .one ![]]]))

/-- Distinguishes the two de Bruijn variables under nested quantifiers. -/
theorem successor_shape :
    (arithmetic% successorWitness) ↔ (∀ n : Nat, ∃ m : Nat, m = n + 1) := Iff.rfl

theorem successor_proof : arithmetic% successorWitness := by
  intro n
  exact ⟨n + 1, rfl⟩

/-- Arithmetic fixture `∀ n, 0 < n ∨ n * 1 = 0`, exercising order, multiplication, and disjunction
translation. -/
def orderOrZero : ArithmeticSentence :=
  .all (.or (.rel .lt ![.func .zero ![], .bvar 0])
    (.rel .eq ![.func .mul ![.bvar 0, .func .one ![]], .func .zero ![]]))

theorem order_shape :
    (arithmetic% orderOrZero) ↔ (∀ n : Nat, 0 < n ∨ n * 1 = 0) := Iff.rfl

theorem order_proof : arithmetic% orderOrZero := by
  intro n
  by_cases h : n = 0
  · exact Or.inr (by simp [h])
  · exact Or.inl (Nat.pos_of_ne_zero h)

/-- Arithmetic fixture `True ∧ (False ∨ ¬(1 < 0))` for connective and negated-relation translation. -/
def logicalConnectives : ArithmeticSentence :=
  .and .verum (.or .falsum (.nrel .lt ![.func .one ![], .func .zero ![]]))

theorem connectives_shape :
    (arithmetic% logicalConnectives) ↔ (True ∧ (False ∨ ¬ (1 : Nat) < 0)) := Iff.rfl

theorem connectives_proof : arithmetic% logicalConnectives :=
  ⟨True.intro, Or.inr (Nat.not_lt_zero _)⟩

/-- Negation in Foundation exchanges quantifiers. This checks the resulting
meaning, rather than asserting a false syntactic equality with Lean's Not. -/
theorem negated_successor_shape :
    (arithmetic% (∼successorWitness)) ↔ (∃ n : Nat, ∀ m : Nat, ¬ m = n + 1) := Iff.rfl

/-- The one-variable formula `x = x`, used to isolate the generated induction proof term. -/
def selfEquality : Semisentence ℒₒᵣ 1 := .rel .eq ![.bvar 0, .bvar 0]

private def reflProof (n : VExpr) : VExpr :=
  .app (.app (.const ``Eq.refl [.succ .zero]) LeanSyntax.natType) n

theorem induction_step_shape :
    (coreExpression% (Induction.stepType (Induction.arithmeticMotive selfEquality))) ↔
      (∀ n : Nat, n = n → Nat.succ n = Nat.succ n) := Iff.rfl

/-- The arithmetic predicate `0 + n = n`, with the induction variable at index zero. -/
def leftZeroAddition : Semisentence ℒₒᵣ 1 :=
  .rel .eq ![.func .add ![.func .zero ![], .bvar 0], .bvar 0]

private def congrSuccProof (a b h : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.app
    (.const ``congrArg [.succ .zero, .succ .zero]) LeanSyntax.natType)
    LeanSyntax.natType) a) b) Induction.succExpr) h

private def leftZeroStep : VExpr :=
  .lam LeanSyntax.natType (.lam (LeanSyntax.formula leftZeroAddition)
    (congrSuccProof (LeanSyntax.binary ``Nat.add Induction.zeroExpr (.bvar 1))
      (.bvar 1) (.bvar 0)))

/-- Check an emitted induction proof against the independently written native proposition.
Unlike a reflexive equality, the successor case consumes the induction hypothesis. -/
theorem generated_induction_proof : ∀ n : Nat, 0 + n = n :=
  coreExpression% (Induction.inductionTerm (Induction.arithmeticMotive leftZeroAddition)
    (reflProof Induction.zeroExpr) leftZeroStep)

/-- The induction predicate `a + (0 + n) = a + n`, with parameter `a` at index one. -/
def parameterizedAddition : Semisentence ℒₒᵣ 2 :=
  .rel .eq ![.func .add ![.bvar 1, .func .add ![.func .zero ![], .bvar 0]],
    .func .add ![.bvar 1, .bvar 0]]

private def parameterizedAdditionProof : VExpr :=
  .lam LeanSyntax.natType
    (Induction.inductionTerm (ParameterizedInduction.arithmeticMotive parameterizedAddition)
      (reflProof (.bvar 0))
      (.lam LeanSyntax.natType (.lam (LeanSyntax.formula parameterizedAddition)
        (congrSuccProof
          (LeanSyntax.binary ``Nat.add (.bvar 2)
            (LeanSyntax.binary ``Nat.add Induction.zeroExpr (.bvar 1)))
          (LeanSyntax.binary ``Nat.add (.bvar 2) (.bvar 1)) (.bvar 0)))))

/-- Check that induction preserves a free arithmetic parameter as well as its hypothesis. -/
theorem generated_parameterized_induction : ∀ a n : Nat, a + (0 + n) = a + n :=
  coreExpression% parameterizedAdditionProof

private def existentialProof : VExpr :=
  ExistentialRules.existsIntroTerm (Induction.arithmeticMotive selfEquality)
    Induction.zeroExpr (reflProof Induction.zeroExpr)

theorem generated_exists_intro : ∃ n : Nat, n = n := coreExpression% existentialProof

theorem generated_exists_elim : True :=
  coreExpression% (ExistentialRules.existsElimTerm (Induction.arithmeticMotive selfEquality)
    LeanSyntax.trueExpr existentialProof
    (.lam LeanSyntax.natType (.lam (LeanSyntax.formula selfEquality) (.const ``True.intro []))))

theorem generated_double_negation : ∀ p : Prop, ¬¬p → p :=
  coreExpression% (.lam LeanTyping.propType
    (.lam (LeanSyntax.notExpr (LeanSyntax.notExpr (.bvar 0)))
      (ClassicalRules.doubleNegationTerm (.bvar 1) (.bvar 0))))

#print axioms successor_shape
#print axioms successor_proof
#print axioms order_proof
#print axioms connectives_proof
#print axioms negated_successor_shape
#print axioms generated_induction_proof
#print axioms generated_double_negation

end VibeMath.Research.KernelChecks
