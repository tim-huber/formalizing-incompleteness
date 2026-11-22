import Research.BetaTyping
import Lean4Lean.Theory.Typing.Strong

/-!
Derive open natural-number recursor computation rules from the stored closed
recursor equations. Every removal of a lambda is justified by typed beta
conversion; the computation rules are not added as new assumptions.
-/

open Lean4Lean

namespace VibeMath.Research.NatRecursorReduction

open NatAdmission BetaTyping

/-- The core constant `Nat` with no universe arguments. -/
def number : VExpr := .const ``Nat []
/-- The core constant `Nat.zero` with no universe arguments. -/
def zero : VExpr := .const ``Nat.zero []
/-- Apply natural-number successor in core syntax. -/
def successor (n : VExpr) : VExpr := .app (.const ``Nat.succ []) n

/-- The type of the natural-number recursor's family in the ambient result universe. -/
def motiveType : VExpr := .forallE number (.sort (.param 0))
/-- The recursor step type, lifting free variables beneath the index and induction-hypothesis
binders. -/
def stepType (m : VExpr) : VExpr := .forallE number
  (.forallE (.app m.lift (.bvar 0)) (.app (m.liftN 2) (successor (.bvar 1))))
/-- Newest-first context containing the recursor step, base case, and motive. -/
def zeroContext : List VExpr := [stepType (.bvar 1), .app (.bvar 0) zero, motiveType]
/-- Extend the recursor context by the predecessor of the successor being reduced. -/
def succContext : List VExpr := number :: zeroContext

/-- Apply `Nat.rec` at the ambient universe parameter to its motive, base, step, and index. -/
def recursor (m z s n : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Nat.rec [.param 0]) m) z) s) n

variable {env : VEnv}
    (nat : env.constants ``Nat = some natConstant)
    (zeroLookup : env.constants ``Nat.zero = some zeroConstant)
    (succLookup : env.constants ``Nat.succ = some succConstant)
    (recLookup : env.constants ``Nat.rec = some recConstant)

include nat zeroLookup succLookup recLookup in
theorem zero_open (equation : env.defeqs zeroEquation) :
    env.IsDefEq 1 zeroContext (recursor (.bvar 2) (.bvar 1) (.bvar 0) zero)
      (.bvar 1) (.app (.bvar 2) zero) := by
  have h : env.IsDefEq 1 zeroContext zeroEquation.lhs zeroEquation.rhs zeroEquation.type :=
    .extra equation (ls := [.param 0]) (by decide) rfl
  have hm := apply_lambdas (a := .bvar 2) h (by type_tac) (by type_tac) (by type_tac)
  have hz := apply_lambdas (a := .bvar 1) hm (by type_tac) (by type_tac) (by type_tac)
  exact apply_lambdas (a := .bvar 0) hz (by type_tac) (by type_tac) (by type_tac)

include nat zeroLookup succLookup recLookup in
theorem succ_open (equation : env.defeqs succEquation) :
    env.IsDefEq 1 succContext
      (recursor (.bvar 3) (.bvar 2) (.bvar 1) (successor (.bvar 0)))
      (.app (.app (.bvar 1) (.bvar 0)) (recursor (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
      (.app (.bvar 3) (successor (.bvar 0))) := by
  have h : env.IsDefEq 1 succContext succEquation.lhs succEquation.rhs succEquation.type :=
    .extra equation (ls := [.param 0]) (by decide) rfl
  have hm := apply_lambdas (a := .bvar 3) h (by type_tac) (by type_tac) (by type_tac)
  have hz := apply_lambdas (a := .bvar 2) hm (by type_tac) (by type_tac) (by type_tac)
  have hs := apply_lambdas (a := .bvar 1) hz (by type_tac) (by type_tac) (by type_tac)
  exact apply_lambdas (a := .bvar 0) hs (by type_tac) (by type_tac) (by type_tac)

include nat in
private theorem motive_isType : env.IsType 1 [] motiveType := ⟨_, by type_tac⟩

include zeroLookup in
private theorem zero_isType : env.IsType 1 [motiveType] (.app (.bvar 0) zero) :=
  ⟨_, by type_tac⟩

include nat succLookup in
private theorem step_isType : env.IsType 1 [.app (.bvar 0) zero, motiveType] (stepType (.bvar 1)) :=
  ⟨_, by type_tac⟩

/-- Apply `Nat.rec` with an explicitly supplied result universe. -/
def recursorAt (u : VLevel) (m z s n : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Nat.rec [u]) m) z) s) n

/-- Substitute motive, base, and step into the recursor context, with the step at index zero. -/
def arguments (m z s : VExpr) : VExpr.Subst := ((VExpr.Subst.id.cons m).cons z).cons s

include nat zeroLookup succLookup in
private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u : VLevel} {m z s : VExpr}
    (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hz : env.HasType U Γ z (.app m zero))
    (hs : env.HasType U Γ s (stepType m)) :
    VEnv.Ctx.SubstEq env U Γ (arguments m z s) (arguments m z s)
      (zeroContext.map (VExpr.instL [u])) := by
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  obtain ⟨_, hM⟩ := motive_isType nat
  obtain ⟨_, hZ⟩ := zero_isType zeroLookup
  obtain ⟨_, hS⟩ := step_isType nat succLookup
  refine .cons (.cons (.cons .nil (hM.instL levels) ?_) (hZ.instL levels) ?_)
    (hS.instL levels) ?_
  · exact hm
  · exact hz
  · simpa [VEnv.HasType, arguments, stepType, successor, number, VExpr.instL, VExpr.subst,
      VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons, VExpr.Subst.lift,
      VExpr.liftN, liftVar, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN_liftN] using hs

include nat zeroLookup succLookup recLookup in
/-- The stored zero rule instantiated with any well-typed motive and branches. -/
theorem zero_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m z s : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs zeroEquation) (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hz : env.HasType U Γ z (.app m zero))
    (hs : env.HasType U Γ s (stepType m)) :
    env.IsDefEq U Γ (recursorAt u m z s zero) z (.app m zero) := by
  have h := (zero_open nat zeroLookup succLookup recLookup equation).instL
    (ls := [u]) (U' := U) (by simpa using hu)
  have out := h.subst ordered (arguments_typed nat zeroLookup succLookup hu hm hz hs) contextWF
  simpa [recursor, recursorAt, zero, VLevel.inst, VExpr.instL, VExpr.subst, arguments,
    VExpr.Subst.cons] using out

include nat zeroLookup succLookup recLookup in
/-- The stored successor rule instantiated with any well-typed arguments. -/
theorem succ_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m z s n : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (equation : env.defeqs succEquation) (hu : u.WF U)
    (hm : env.HasType U Γ m (.forallE number (.sort u)))
    (hz : env.HasType U Γ z (.app m zero))
    (hs : env.HasType U Γ s (stepType m)) (hn : env.HasType U Γ n number) :
    env.IsDefEq U Γ (recursorAt u m z s (successor n))
      (.app (.app s n) (recursorAt u m z s n)) (.app m (successor n)) := by
  have h := (succ_open nat zeroLookup succLookup recLookup equation).instL
    (ls := [u]) (U' := U) (by simpa using hu)
  have args : VEnv.Ctx.SubstEq env U Γ ((arguments m z s).cons n) ((arguments m z s).cons n)
      (succContext.map (VExpr.instL [u])) :=
    .cons (arguments_typed nat zeroLookup succLookup hu hm hz hs)
      (VEnv.HasType.const nat (by simp) rfl) hn
  have out := h.subst ordered args contextWF
  simpa [recursor, recursorAt, successor, VLevel.inst, VExpr.instL, VExpr.subst, arguments,
    VExpr.Subst.cons] using out

end VibeMath.Research.NatRecursorReduction
