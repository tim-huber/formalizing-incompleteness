import Research.ParameterizedInduction
import Research.ImplicationTranslation

/-!
Internalize the Nat recursor rule as a proposition with an actual core proof.
All constructions allow an arbitrary ambient context and a dependent motive.
-/

open Lean4Lean

namespace VibeMath.Research.InductionAxiom

open LeanSyntax LeanTyping PropositionalRules ContextualLogic QuantifiedLogic
open Induction (zeroExpr succExpr natRecType inductionTerm)
open ParameterizedInduction (stepType allType)

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    {Γ : List VExpr} {motive : VExpr}

@[simp] theorem lift_allType (m : VExpr) : (allType m).lift = allType m.lift := by
  simp [allType, VExpr.liftN, VExpr.liftN'_liftN_lo, VExpr.liftN_liftN, natType]

@[simp] theorem lift_stepType (m : VExpr) : (stepType m).lift = stepType m.lift := by
  simp [stepType, VExpr.liftN, VExpr.liftN'_liftN_lo, VExpr.liftN_liftN,
    natType, succExpr, liftVar]

include A in
theorem zero_typed : env.HasType 0 Γ zeroExpr natType :=
  .constDF A.zero (by simp) (by simp) rfl .nil

include A in
theorem succ_typed {t : VExpr} (ht : env.HasType 0 Γ t natType) :
    env.HasType 0 Γ (.app succExpr t) natType := by
  have hs : env.HasType 0 Γ succExpr unaryNat :=
    .constDF A.succ (by simp) (by simp) rfl .nil
  exact .appDF hs ht

theorem apply_typed {t : VExpr}
    (hm : env.HasType 0 Γ motive (.forallE natType propType))
    (ht : env.HasType 0 Γ t natType) :
    env.HasType 0 Γ (.app motive t) propType := .appDF hm ht

include ordered in
theorem motive_weak (extra : VExpr)
    (hm : env.HasType 0 Γ motive (.forallE natType propType)) :
    env.HasType 0 (extra :: Γ) motive.lift (.forallE natType propType) := hm.weak ordered

include ordered A in
theorem step_typed (hm : env.HasType 0 Γ motive (.forallE natType propType)) :
    env.HasType 0 Γ (stepType motive) propType := by
  have hm' := motive_weak ordered natType hm
  have hx : env.HasType 0 (natType :: Γ) (.bvar 0) natType := .bvar .zero
  have hp := apply_typed hm' hx
  have hq := apply_typed hm' (succ_typed A hx)
  have h := all_typed A (ClassicalRules.arrow_typed ordered hp hq)
  simpa [all, arrow, stepType, VExpr.liftN, VExpr.liftN_liftN, succExpr, liftVar] using h

include ordered A in
/-- A core proof of `P 0 → (∀ n, P n → P (succ n)) → ∀ n, P n`. -/
theorem native_axiom
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    (hm : env.HasType 0 Γ motive (.forallE natType propType)) :
    Derives env Γ (arrow (.app motive zeroExpr) (arrow (stepType motive) (allType motive))) := by
  apply Derives.imp_intro (apply_typed hm (zero_typed A))
  simp only [lift_arrow, lift_stepType, lift_allType]
  apply Derives.imp_intro (step_typed ordered A (motive_weak ordered _ hm))
  simp only [lift_allType]
  have hb : env.HasType 0 (stepType motive.lift :: .app motive zeroExpr :: Γ)
      (.bvar 1) (.app motive.lift.lift zeroExpr) := .bvar (.succ .zero)
  have hs : env.HasType 0 (stepType motive.lift :: .app motive zeroExpr :: Γ)
      (.bvar 0) (stepType motive.lift.lift) := by
    simpa using (show env.HasType 0 (stepType motive.lift :: .app motive zeroExpr :: Γ)
      (.bvar 0) (stepType motive.lift).lift from .bvar .zero)
  exact ⟨_, ParameterizedInduction.recursor_induction recursor
    (motive_weak ordered _ (motive_weak ordered _ hm)) hb hs⟩

include ordered in
theorem arrow_congr {p p' q q' : VExpr}
    (hp : env.IsDefEq 0 Γ p p' propType) (hq : env.IsDefEq 0 Γ q q' propType) :
    env.IsDefEq 0 Γ (arrow p q) (arrow p' q') propType := by
  have h := VEnv.IsDefEq.forallEDF hp (hq.weak (B := p) ordered)
  have levels : env.IsDefEq 0 Γ (.sort (.imax .zero .zero)) propType
      (.sort (.succ (.imax .zero .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels h

include A in
theorem all_congr {p q : VExpr}
    (h : env.IsDefEq 0 (natType :: Γ) p q propType) :
    env.IsDefEq 0 Γ (all p) (all q) propType := by
  have h' := VEnv.IsDefEq.forallEDF (A.nat_typed Γ) h
  have levels : env.IsDefEq 0 Γ (.sort (.imax (.succ .zero) .zero)) propType
      (.sort (.succ (.imax (.succ .zero) .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels h'

/-- Substitute the successor of the freshly bound number, retaining outer parameters. -/
def successorBody (p : VExpr) : VExpr :=
  (insert p).inst (.app succExpr (.bvar 0))

include ordered A in
/-- Beta-normalized induction, still valid in any ambient context. -/
theorem predicate_axiom
    (recursor : env.constants ``Nat.rec = some ⟨1, natRecType⟩)
    {p : VExpr} (hp : env.HasType 0 (natType :: Γ) p propType) :
    Derives env Γ (arrow (p.inst zeroExpr)
      (arrow (all (arrow p (successorBody p))) (all p))) := by
  let m := VExpr.lam natType p
  have hm : env.HasType 0 Γ m (.forallE natType propType) := .lamDF (A.nat_typed Γ) hp
  have hb : env.IsDefEq 0 Γ (.app m zeroExpr) (p.inst zeroExpr) propType :=
    .beta hp (zero_typed A)
  have hcurrent : env.IsDefEq 0 (natType :: Γ) (.app m.lift (.bvar 0)) p propType :=
    predicate_at_fresh ordered hp
  have hnext : env.IsDefEq 0 (natType :: Γ)
      (.app m.lift (.app succExpr (.bvar 0))) (successorBody p) propType :=
    .beta (body_weak ordered natType hp) (succ_typed A (.bvar .zero))
  have hstep : env.IsDefEq 0 Γ (stepType m) (all (arrow p (successorBody p))) propType := by
    have h := all_congr A (arrow_congr ordered hcurrent hnext)
    simpa [all, arrow, stepType, VExpr.liftN, VExpr.liftN_liftN, succExpr, liftVar] using h
  have hall : env.IsDefEq 0 Γ (allType m) (all p) propType := all_congr A hcurrent
  obtain ⟨proof, hproof⟩ := native_axiom ordered A recursor hm
  exact ⟨proof, .defeqDF (arrow_congr ordered hb (arrow_congr ordered hstep hall)) hproof⟩

end VibeMath.Research.InductionAxiom
