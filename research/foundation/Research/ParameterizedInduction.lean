import Research.QuantifiedLogic
import Research.Induction
import Lean4Lean.Theory.Typing.Lemmas

/-!
# Induction with arbitrary outer number parameters

Unlike the closed-predicate construction, the predicate here can refer to the
ambient context. Every passage through a binder lifts those references. The
general recursor application requires no closedness assumption. The arithmetic
specialization uses Lean4Lean's proved weakening theorem in an ordered environment.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.ParameterizedInduction

open LeanSyntax LeanTyping LeanTyping.Signature Induction

/-- The induction step type with all motive parameters lifted correctly beneath the index and
hypothesis binders. -/
def stepType (motive : VExpr) : VExpr :=
  .forallE natType (.forallE (.app motive.lift (.bvar 0))
    (.app (motive.liftN 2) (.app succExpr (.bvar 1))))

/-- Universally close the induction variable while lifting the motive's remaining free parameters. -/
def allType (motive : VExpr) : VExpr :=
  .forallE natType (.app motive.lift (.bvar 0))

theorem recursor_induction {env : VEnv}
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    {Γ : List VExpr} {motive base step : VExpr}
    (hm : env.HasType 0 Γ motive (.forallE natType propType))
    (hb : env.HasType 0 Γ base (.app motive zeroExpr))
    (hs : env.HasType 0 Γ step (stepType motive)) :
    env.HasType 0 Γ (inductionTerm motive base step) (allType motive) := by
  have hc : env.HasType 0 Γ (.const ``Nat.rec [.zero]) (natRecType.instL [.zero]) :=
    .constDF recursor (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have h₁ := VEnv.IsDefEq.appDF hc hm
  have h₁' : env.HasType 0 Γ (.app (.const ``Nat.rec [.zero]) motive)
      (.forallE (.app motive zeroExpr)
        (.forallE ((stepType motive).lift) ((allType motive).liftN 2))) := by
    simpa [VEnv.HasType, natRecType, VExpr.instL, VLevel.inst, VExpr.inst,
      VExpr.instVar, natType, zeroExpr, succExpr, propType, stepType, allType,
      VExpr.liftN, VExpr.liftN'_liftN_lo, liftVar] using h₁
  have h₂ := VEnv.IsDefEq.appDF h₁' hb
  have h₂' : env.HasType 0 Γ (.app (.app (.const ``Nat.rec [.zero]) motive) base)
      (.forallE (stepType motive) (allType motive).lift) := by
    simpa [VEnv.HasType, VExpr.inst, VExpr.inst_lift, VExpr.inst_liftN_lo] using h₂
  have h₃ := VEnv.IsDefEq.appDF h₂' hs
  simpa only [VEnv.HasType, inductionTerm, VExpr.inst_lift] using h₃

/-- Abstract the induction variable of a translated formula while retaining its other arithmetic
parameters. -/
def arithmeticMotive {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) : VExpr :=
  .lam natType (formula p)

/-- Induction for a formula with any finite number of outer parameters and
arbitrary internal quantifiers. The produced proof lives in that same context. -/
theorem arithmetic_induction {env : VEnv} (ordered : env.Ordered) (S : Signature env)
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) {base step : VExpr}
    (hb : env.HasType 0 (natContext n) base (formula (instantiate p (.func .zero ![]))))
    (hs : env.HasType 0 (natContext n) step (stepType (arithmeticMotive p))) :
    env.HasType 0 (natContext n) (inductionTerm (arithmeticMotive p) base step)
      (formula (.all p)) := by
  have hzero : env.HasType 0 (natContext n) zeroExpr natType :=
    S.term_typed (n := n) (.func .zero ![])
  have hbaseEq : env.IsDefEq 0 (natContext n) (.app (arithmeticMotive p) zeroExpr)
      (formula (instantiate p (.func .zero ![]))) propType := by
    rw [formula_instantiate]
    exact .beta (S.formula_typed p) hzero
  have hb' : env.HasType 0 (natContext n) base (.app (arithmeticMotive p) zeroExpr) :=
    .defeqDF (.symm hbaseEq) hb
  have hrec := recursor_induction recursor
    (VEnv.IsDefEq.lamDF (S.nat_typed _) (S.formula_typed p)) hb' hs
  -- The shared binder lemma handles weakening and substitution at the fresh number.
  have hbody := QuantifiedLogic.predicate_at_fresh ordered (S.formula_typed p)
  have hall := VEnv.IsDefEq.forallEDF (S.nat_typed _) hbody
  exact .defeqDF hall hrec

#print axioms arithmetic_induction

end VibeMath.Research.ParameterizedInduction
