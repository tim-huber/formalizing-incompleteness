import Research.NatRecursorReduction
import Research.BetaTypeTactic

/-! Computation of the native Nat.casesOn wrapper, derived from its admitted
body and the primitive Nat.rec equations. -/

open Lean4Lean

namespace VibeMath.Research.NatCasesReduction

open NatRecursorDefinitions BetaTyping
open NatRecursorReduction (number zero successor motiveType)

/-- The successor case of nonrecursive case analysis. -/
def succType (m : VExpr) : VExpr := .forallE number (.app m.lift (successor (.bvar 0)))
/-- Newest-first context: successor case, zero case, index, motive. -/
def context : List VExpr := [succType (.bvar 2), .app (.bvar 1) zero, number, motiveType]
/-- Apply the native case-analysis wrapper. -/
def casesCall (m n z s : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Nat.casesOn [.param 0]) m) n) z) s
/-- Adapt a nonrecursive successor case to the primitive recursion step. -/
def branch (m s : VExpr) : VExpr :=
  .lam number (.lam (.app m.lift (.bvar 0)) (.app (s.liftN 2) (.bvar 1)))
/-- The wrapper's primitive recursive expansion. -/
def computation (m n z s : VExpr) : VExpr :=
  NatRecursorReduction.recursorAt (.param 0) m z (branch m s) n

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)

include nat zeroLookup succLookup recLookup in
theorem unfold_open (equation : env.defeqs casesOn.toDefEq) :
    env.IsDefEq 1 context (casesCall (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
      (computation (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.bvar 2)) := by
  have hδ : env.IsDefEq 1 context (.const ``Nat.casesOn [.param 0]) casesOn.value casesOn.type :=
    .extra equation (ls := [.param 0]) (by decide) rfl
  have hm := apply_lambda_right (a := .bvar 3) hδ (by beta_type) (by beta_type)
  have hn := apply_lambda_right (a := .bvar 2) hm (by beta_type) (by beta_type)
  have hz := apply_lambda_right (a := .bvar 1) hn (by beta_type) (by beta_type)
  exact apply_lambda_right (a := .bvar 0) hz (by beta_type) (by beta_type)

/-- Substitute the motive, index, and both cases into the wrapper context. -/
def arguments (m n z s : VExpr) : VExpr.Subst :=
  (((VExpr.Subst.id.cons m).cons n).cons z).cons s

include nat zeroLookup succLookup in
private theorem arguments_typed {Γ : List VExpr} {m n z s : VExpr}
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hz : env.HasType 1 Γ z (.app m zero)) (hs : env.HasType 1 Γ s (succType m)) :
    VEnv.Ctx.SubstEq env 1 Γ (arguments m n z s) (arguments m n z s) context := by
  have hM : env.HasType 1 [] motiveType (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
    by beta_type
  have hZ : env.HasType 1 [number, motiveType] (.app (.bvar 1) zero) (.sort (.param 0)) :=
    by beta_type
  have hS : env.HasType 1 [.app (.bvar 1) zero, number, motiveType] (succType (.bvar 2))
      (.sort (.imax (.succ .zero) (.param 0))) := by beta_type
  refine .cons (.cons (.cons (.cons .nil hM hm) (by beta_type) hn) hZ hz) hS ?_
  simpa [VEnv.HasType, succType, successor, number, arguments, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift,
    VExpr.liftN, liftVar, VExpr.liftN_liftN] using hs

include nat zeroLookup succLookup recLookup in
theorem unfold_rule {Γ : List VExpr} {m n z s : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs casesOn.toDefEq)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hz : env.HasType 1 Γ z (.app m zero)) (hs : env.HasType 1 Γ s (succType m)) :
    env.IsDefEq 1 Γ (casesCall m n z s) (computation m n z s) (.app m n) := by
  have source := unfold_open nat zeroLookup succLookup recLookup equation
  have out := source.subst ordered (arguments_typed nat zeroLookup succLookup hm hn hz hs) contextWF
  simpa [casesCall, computation, NatRecursorReduction.recursorAt, branch, number,
    arguments, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
    ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN] using out

include nat zeroLookup succLookup in
private theorem branch_typed {Γ : List VExpr} {m n z s : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1))
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hz : env.HasType 1 Γ z (.app m zero)) (hs : env.HasType 1 Γ s (succType m)) :
    env.HasType 1 Γ (branch m s) (NatRecursorReduction.stepType m) := by
  have source : env.HasType 1 context (branch (.bvar 3) (.bvar 0))
      (NatRecursorReduction.stepType (.bvar 3)) := by beta_type
  have out := source.subst ordered (arguments_typed nat zeroLookup succLookup hm hn hz hs) contextWF
  simpa [branch, NatRecursorReduction.stepType, successor, number, arguments,
    VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift',
    VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN] using out

include nat zeroLookup succLookup recLookup in
/-- Case analysis at zero returns the zero case. -/
theorem zero_rule {Γ : List VExpr} {m z s : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation)
    (hm : env.HasType 1 Γ m motiveType)
    (hz : env.HasType 1 Γ z (.app m zero)) (hs : env.HasType 1 Γ s (succType m)) :
    env.IsDefEq 1 Γ (casesCall m zero z s) z (.app m zero) := by
  have hzero : env.HasType 1 Γ zero number := by beta_type
  have hb := branch_typed nat zeroLookup succLookup ordered contextWF hm hzero hz hs
  have hrec := NatRecursorReduction.zero_rule nat zeroLookup succLookup recLookup
    ordered contextWF recEquation (by decide) hm hz hb
  exact (unfold_rule nat zeroLookup succLookup recLookup ordered contextWF equation hm hzero hz hs).trans hrec

/-- The wrapper context extended by a recursive value, which case analysis ignores. -/
def stepContext : List VExpr := .app (.bvar 3) (.bvar 2) :: context

include nat in
private theorem branch_beta_open :
    env.IsDefEq 1 stepContext
      (.app (.app (branch (.bvar 4) (.bvar 1)) (.bvar 3)) (.bvar 0))
      (.app (.bvar 1) (.bvar 3)) (.app (.bvar 4) (successor (.bvar 3))) := by
  have hbranch : env.HasType 1 stepContext (branch (.bvar 4) (.bvar 1))
      (NatRecursorReduction.stepType (.bvar 4)) := by beta_type
  have first := apply_lambda_right (a := .bvar 3) hbranch (by beta_type) (by beta_type)
  exact apply_lambda_right (a := .bvar 0) first (by beta_type) (by beta_type)

include nat zeroLookup succLookup in
private theorem branch_beta {Γ : List VExpr} {m n z s ih : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1))
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hz : env.HasType 1 Γ z (.app m zero)) (hs : env.HasType 1 Γ s (succType m))
    (hih : env.HasType 1 Γ ih (.app m n)) :
    env.IsDefEq 1 Γ (.app (.app (branch m s) n) ih) (.app s n) (.app m (successor n)) := by
  have args : VEnv.Ctx.SubstEq env 1 Γ ((arguments m n z s).cons ih)
      ((arguments m n z s).cons ih) stepContext :=
    .cons (arguments_typed nat zeroLookup succLookup hm hn hz hs) (by beta_type) hih
  have out := (branch_beta_open nat).subst ordered args contextWF
  simpa [branch, successor, number, arguments, VExpr.subst, VExpr.Subst.cons,
    VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN,
    liftVar, VExpr.liftN_liftN] using out

include nat zeroLookup succLookup recLookup in
/-- Case analysis at a successor calls the successor case with its predecessor. -/
theorem succ_rule {Γ : List VExpr} {m n z s : VExpr} (ordered : env.Ordered)
    (contextWF : OnCtx Γ (env.IsType 1)) (equation : env.defeqs casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation)
    (hm : env.HasType 1 Γ m motiveType) (hn : env.HasType 1 Γ n number)
    (hz : env.HasType 1 Γ z (.app m zero)) (hs : env.HasType 1 Γ s (succType m)) :
    env.IsDefEq 1 Γ (casesCall m (successor n) z s) (.app s n) (.app m (successor n)) := by
  have hsn : env.HasType 1 Γ (successor n) number :=
    VEnv.HasType.app (VEnv.HasType.const succLookup (by decide) rfl) hn
  have hb := branch_typed nat zeroLookup succLookup ordered contextWF hm hn hz hs
  have hrec := NatRecursorReduction.succ_rule nat zeroLookup succLookup recLookup
    ordered contextWF recEquation (by decide) hm hz hb hn
  have previous := unfold_rule nat zeroLookup succLookup recLookup
    ordered contextWF equation hm hn hz hs
  have hbeta := branch_beta nat zeroLookup succLookup ordered contextWF hm hn hz hs previous.hasType.2
  exact (unfold_rule nat zeroLookup succLookup recLookup ordered contextWF equation hm hsn hz hs).trans
    (hrec.trans hbeta)

/-- The complete native zero equation, with all dependent arguments explicit. -/
def zeroEquation : VDefEq := vdefeq((m : Nat → Sort u) (z : m Nat.zero)
  (s : (n : Nat) → m (Nat.succ n)) => @Nat.casesOn m Nat.zero z s ≡ z)

/-- The complete native successor equation. -/
def succEquation : VDefEq := vdefeq((m : Nat → Sort u) (n : Nat) (z : m Nat.zero)
  (s : (k : Nat) → m (Nat.succ k)) => @Nat.casesOn m (Nat.succ n) z s ≡ s n)

/-- The zero equation follows in the concrete wrapper environment. -/
theorem base_zero : (FiniteCertificates.environment objects).IsDefEq
    zeroEquation.uvars [] zeroEquation.lhs zeroEquation.rhs zeroEquation.type := by
  refine VEnv.IsDefEq.lamDF (by beta_type)
    (VEnv.IsDefEq.lamDF (by beta_type) (VEnv.IsDefEq.lamDF (by beta_type) ?_))
  exact zero_rule rfl rfl rfl rfl base_ordered
    ⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩
    (by decide) (by decide) (by beta_type) (by beta_type) (by beta_type)

/-- The successor equation follows in that same concrete environment. -/
theorem base_succ : (FiniteCertificates.environment objects).IsDefEq
    succEquation.uvars [] succEquation.lhs succEquation.rhs succEquation.type := by
  refine VEnv.IsDefEq.lamDF (by beta_type) (VEnv.IsDefEq.lamDF (by beta_type)
    (VEnv.IsDefEq.lamDF (by beta_type) (VEnv.IsDefEq.lamDF (by beta_type) ?_)))
  exact succ_rule rfl rfl rfl rfl base_ordered
    ⟨⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩
    (by decide) (by decide) (by beta_type) (by beta_type) (by beta_type) (by beta_type)

end VibeMath.Research.NatCasesReduction
