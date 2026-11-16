import Research.Substitution
import Research.LeanTyping

/-!
# Arithmetic induction from the actual Nat recursor

Construct a Lean4Lean proof of `∀ n, P(n)` for any translated arithmetic
predicate P, given a base proof and an induction-step proof. The only additional
environment assumption is the precise type of `Nat.rec`; the induction rule
itself is derived using core typing constructors.

This is an induction *rule*. Foundation's induction axioms use its classical
negation-normal-form encoding of implication; connecting that encoding to this
rule remains part of proof translation.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.Induction

open LeanSyntax LeanTyping LeanTyping.Signature

/-- The core constant `Nat.zero` with no universe arguments. -/
def zeroExpr : VExpr := .const ``Nat.zero []
/-- The core constant `Nat.succ` with no universe arguments. -/
def succExpr : VExpr := .const ``Nat.succ []

/-- The polymorphic type of Lean's actual Nat.rec, with its universe parameter
represented as param 0. Binder indices account for motive, base, step, and n. -/
def natRecType : VExpr :=
  .forallE (.forallE natType (.sort (.param 0)))
    (.forallE (.app (.bvar 0) zeroExpr)
      (.forallE
        (.forallE natType
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app succExpr (.bvar 1)))))
        (.forallE natType (.app (.bvar 3) (.bvar 0)))))

/-- The step premise for a motive already expressed in the binder contexts used here: a proof at `n`
gives one at its successor. -/
def stepType (motive : VExpr) : VExpr :=
  .forallE natType (.forallE (.app motive (.bvar 0))
    (.app motive (.app succExpr (.bvar 1))))

/-- Universally quantify the supplied motive over the newest natural-number variable. -/
def allType (motive : VExpr) : VExpr :=
  .forallE natType (.app motive (.bvar 0))

/-- Apply the proposition-valued `Nat.rec` to an explicit motive, base proof, and step proof. -/
def inductionTerm (motive base step : VExpr) : VExpr :=
  .app (.app (.app (.const ``Nat.rec [.zero]) motive) base) step

private theorem recursor_typed {env : VEnv}
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩) :
    env.HasType 0 [] (.const ``Nat.rec [.zero]) (natRecType.instL [.zero]) :=
  .constDF recursor (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)

/-- Apply Nat.rec at Prop. Closedness permits the motive to pass through the
base- and step-proof binders without changing its variable references. -/
theorem recursor_induction {env : VEnv}
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    {motive base step : VExpr} (closed : motive.Closed)
    (hm : env.HasType 0 [] motive (.forallE natType propType))
    (hb : env.HasType 0 [] base (.app motive zeroExpr))
    (hs : env.HasType 0 [] step (stepType motive)) :
    env.HasType 0 [] (inductionTerm motive base step) (allType motive) := by
  have h₁ := VEnv.IsDefEq.appDF (recursor_typed recursor) hm
  have h₁' : env.HasType 0 [] (.app (.const ``Nat.rec [.zero]) motive)
      (.forallE (.app motive zeroExpr) (.forallE (stepType motive) (allType motive))) := by
    simpa [VEnv.HasType, natRecType, VExpr.instL, VLevel.inst, VExpr.inst,
      VExpr.instVar, natType, zeroExpr, succExpr, propType, stepType, allType,
      closed.liftN_eq (Nat.zero_le _)] using h₁
  have h₂ := VEnv.IsDefEq.appDF h₁' hb
  have h₂' : env.HasType 0 [] (.app (.app (.const ``Nat.rec [.zero]) motive) base)
      (.forallE (stepType motive) (allType motive)) := by
    simpa [VEnv.HasType, VExpr.inst, VExpr.instVar, natType, succExpr, stepType, allType,
      closed.instN_eq (Nat.zero_le _)] using h₂
  have h₃ := VEnv.IsDefEq.appDF h₂' hs
  simpa [VEnv.HasType, inductionTerm, VExpr.inst, VExpr.instVar, natType, allType,
    closed.instN_eq (Nat.zero_le _)] using h₃

/-- Abstract the free natural-number variable of a translated one-variable arithmetic formula. -/
def arithmeticMotive (p : Semisentence ℒₒᵣ 1) : VExpr :=
  .lam natType (formula p)

theorem arithmeticMotive_closed (p : Semisentence ℒₒᵣ 1) :
    (arithmeticMotive p).Closed := ⟨trivial, formula_scoped p⟩

theorem formula_typed_more {env : VEnv} (S : Signature env)
    {n m : Nat} (p : Semisentence ℒₒᵣ n) (h : n ≤ m) :
    env.HasType 0 (natContext m) (formula p) propType := by
  rw [← formula_castLE p h]
  exact S.formula_typed _

/-- One proof construction works for every arithmetic predicate, without any
restriction on the number or alternation of its internal quantifiers. -/
theorem arithmetic_induction {env : VEnv} (S : Signature env)
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    (p : Semisentence ℒₒᵣ 1) {base step : VExpr}
    (hb : env.HasType 0 [] base (formula (instantiate p (.func .zero ![]))))
    (hs : env.HasType 0 [] step (stepType (arithmeticMotive p))) :
    env.HasType 0 [] (inductionTerm (arithmeticMotive p) base step)
      (formula (.all p)) := by
  have hzero : env.HasType 0 [] zeroExpr natType := S.term_typed (n := 0) (.func .zero ![])
  have hbaseEq : env.IsDefEq 0 [] (.app (arithmeticMotive p) zeroExpr)
      (formula (instantiate p (.func .zero ![]))) propType := by
    rw [formula_instantiate]
    exact .beta (S.formula_typed p) hzero
  have hb' : env.HasType 0 [] base (.app (arithmeticMotive p) zeroExpr) :=
    .defeqDF (.symm hbaseEq) hb
  have hrec := recursor_induction recursor (arithmeticMotive_closed p)
    (VEnv.IsDefEq.lamDF (S.nat_typed []) (S.formula_typed p)) hb' hs
  have identity : (formula p).inst (.bvar 0) = formula p := by
    simpa [(formula_scoped p).liftN_eq (Nat.le_refl 1)] using
      VExpr.inst_liftN_bvar (formula p) 0
  have hbody : env.IsDefEq 0 [natType]
      (.app (arithmeticMotive p) (.bvar 0)) (formula p) propType := by
    have h := VEnv.IsDefEq.beta (formula_typed_more S p (show 1 ≤ 2 by decide))
      (show env.HasType 0 [natType] (.bvar 0) natType from .bvar .zero)
    simpa [identity, VExpr.inst, propType, arithmeticMotive] using h
  have hall := VEnv.IsDefEq.forallEDF (S.nat_typed []) hbody
  exact .defeqDF hall hrec

#print axioms recursor_induction
#print axioms arithmetic_induction

end VibeMath.Research.Induction
