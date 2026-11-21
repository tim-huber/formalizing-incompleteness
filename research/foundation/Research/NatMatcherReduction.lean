import Research.NatAddMatcher
import Research.NatCasesInstances

/-! Computation of the shared binary matcher used by native addition and
multiplication. The name is a parameter, while the admitted body and signature
are fixed to the checked native matching scheme. -/

open Lean4Lean

namespace VibeMath.Research.NatMatcherReduction

open BetaTyping
open NatRecursorReduction (number zero successor)
open NatAddMatcher (motiveType context)

/-- The fixed defining equation with a supplied matcher name. -/
def equation (name : Lean.Name) : VDefEq :=
  { uvars := 1, type := NatAddMatcher.matcher.type,
    lhs := .const name [.param 0], rhs := NatAddMatcher.matcher.value }
/-- Apply the shared matcher to its motive, operands, and cases. -/
def matchCall (name : Lean.Name) (m a n z s : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.const name [.param 0]) m) a) n) z) s
/-- Fix the first operand in the binary motive. -/
def caseMotive (m a : VExpr) : VExpr :=
  .lam number (.app (.app m.lift a.lift) (.bvar 0))
/-- Fix the first operand in the successor case. -/
def caseBranch (s a : VExpr) : VExpr :=
  .lam number (.app (.app s.lift a.lift) (.bvar 0))
/-- The matcher's explicit case-analysis expansion. -/
def computation (m a n z s : VExpr) : VExpr :=
  NatCasesReduction.casesCall (caseMotive m a) n (.app z a) (caseBranch s a)
/-- The zero-case function type for a supplied binary motive. -/
def zeroType (m : VExpr) : VExpr := .forallE number (.app (.app m.lift (.bvar 0)) zero)
/-- The successor-case function type for that motive. -/
def succType (m : VExpr) : VExpr := .forallE number
  (.forallE number (.app (.app (m.liftN 2) (.bvar 1)) (successor (.bvar 0))))

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (casesLookup : env.constants ``Nat.casesOn = some NatRecursorDefinitions.casesOn.toVConstant)

include nat zeroLookup succLookup casesLookup in
theorem unfold_open (name : Lean.Name) (definition : env.defeqs (equation name)) :
    env.IsDefEq 1 context (matchCall name (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
      (computation (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
      (.app (.app (.bvar 4) (.bvar 3)) (.bvar 2)) := by
  have hδ : env.IsDefEq 1 context (.const name [.param 0])
      NatAddMatcher.matcher.value NatAddMatcher.matcher.type :=
    .extra definition (ls := [.param 0]) (by decide) rfl
  have hm := apply_lambda_right (a := .bvar 4) hδ (by beta_type) (by beta_type)
  have ha := apply_lambda_right (a := .bvar 3) hm (by beta_type) (by beta_type)
  have hn := apply_lambda_right (a := .bvar 2) ha (by beta_type) (by beta_type)
  have hz := apply_lambda_right (a := .bvar 1) hn (by beta_type) (by beta_type)
  exact apply_lambda_right (a := .bvar 0) hz (by beta_type) (by beta_type)

/-- The same matcher application at an arbitrary result universe. -/
def call (u : VLevel) (name : Lean.Name) (m a n z s : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.const name [u]) m) a) n) z) s
/-- Substitute all five matcher arguments into its open context. -/
def arguments (m a n z s : VExpr) : VExpr.Subst :=
  ((((VExpr.Subst.id.cons m).cons a).cons n).cons z).cons s

include nat zeroLookup succLookup in
private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u : VLevel} {m a n z s : VExpr}
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.forallE number (.sort u))))
    (ha : env.HasType U Γ a number) (hn : env.HasType U Γ n number)
    (hz : env.HasType U Γ z (zeroType m)) (hs : env.HasType U Γ s (succType m)) :
    VEnv.Ctx.SubstEq env U Γ (arguments m a n z s) (arguments m a n z s)
      (context.map (VExpr.instL [u])) := by
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have hM : env.HasType 1 [] motiveType
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ (.param 0))))) := by beta_type
  have hZ : env.HasType 1 [number, number, motiveType] NatAddMatcher.zeroBranchType
      (.sort (.imax (.succ .zero) (.param 0))) := by beta_type
  have hS : env.HasType 1 [NatAddMatcher.zeroBranchType, number, number, motiveType]
      NatAddMatcher.succBranchType (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.param 0)))) :=
    by beta_type
  refine .cons (.cons (.cons (.cons (.cons .nil (hM.instL levels) hm)
    (VEnv.HasType.const nat (by simp) rfl) ha) (VEnv.HasType.const nat (by simp) rfl) hn)
    (hZ.instL levels) ?_) (hS.instL levels) ?_
  · simpa [VEnv.HasType, NatAddMatcher.zeroBranchType, zeroType, zero, number, NatBelowDefinition.number, arguments,
      VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
      ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN] using hz
  · simpa [VEnv.HasType, NatAddMatcher.succBranchType, succType, successor, number, NatBelowDefinition.number, arguments,
      VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons, VExpr.Subst.lift,
      ← VExpr.lift_eq_lift', VExpr.lift, VExpr.liftN, liftVar, VExpr.liftN_liftN] using hs

include nat zeroLookup succLookup casesLookup in
/-- Unfold either arithmetic matcher at arbitrary universes and typed arguments. -/
theorem unfold_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m a n z s : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (name : Lean.Name) (definition : env.defeqs (equation name))
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.forallE number (.sort u))))
    (ha : env.HasType U Γ a number) (hn : env.HasType U Γ n number)
    (hz : env.HasType U Γ z (zeroType m)) (hs : env.HasType U Γ s (succType m)) :
    env.IsDefEq U Γ (call u name m a n z s)
      (NatCasesInstances.casesCall u (caseMotive m a) n (.app z a) (caseBranch s a))
      (.app (.app m a) n) := by
  have source := unfold_open nat zeroLookup succLookup casesLookup name definition
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have out := (source.instL levels).subst ordered
    (arguments_typed nat zeroLookup succLookup hu hm ha hn hz hs) contextWF
  simpa [call, matchCall, computation, NatCasesReduction.casesCall, NatCasesInstances.casesCall,
    caseMotive, caseBranch, number, arguments, VExpr.instL, VLevel.inst, VExpr.subst,
    VExpr.Subst.cons, VExpr.Subst.lift, ← VExpr.lift_eq_lift', VExpr.lift,
    VExpr.liftN, liftVar, VExpr.liftN_liftN] using out

include nat zeroLookup succLookup in
private theorem context_wf : OnCtx context (env.IsType 1) :=
  ⟨⟨⟨⟨⟨trivial, _, by beta_type⟩, _, by beta_type⟩, _, by beta_type⟩,
    _, by beta_type⟩, _, by beta_type⟩

include nat zeroLookup succLookup recLookup casesLookup in
private theorem zero_open (ordered : env.Ordered) (name : Lean.Name)
    (definition : env.defeqs (equation name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation) :
    env.IsDefEq 1 context (call (.param 0) name (.bvar 4) (.bvar 3) zero (.bvar 1) (.bvar 0))
      (.app (.bvar 1) (.bvar 3)) (.app (.app (.bvar 4) (.bvar 3)) zero) := by
  have hctx := context_wf nat zeroLookup succLookup
  have unfolded := unfold_rule nat zeroLookup succLookup casesLookup ordered hctx name definition
    (u := .param 0) (m := .bvar 4) (a := .bvar 3) (n := zero) (z := .bvar 1) (s := .bvar 0)
    (by decide) (by beta_type) (by beta_type) (by beta_type) (by beta_type) (by beta_type)
  have reduced := NatCasesReduction.zero_rule nat zeroLookup succLookup recLookup ordered hctx
    casesEquation recEquation (m := caseMotive (.bvar 4) (.bvar 3)) (z := .app (.bvar 1) (.bvar 3))
    (s := caseBranch (.bvar 0) (.bvar 3)) (by beta_type) (by beta_type) (by beta_type)
  exact unfolded.trans (convert_eq reduced
    (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by beta_type) (by beta_type)))

include nat zeroLookup succLookup recLookup casesLookup in
private theorem succ_open (ordered : env.Ordered) (name : Lean.Name)
    (definition : env.defeqs (equation name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation) :
    env.IsDefEq 1 context
      (call (.param 0) name (.bvar 4) (.bvar 3) (successor (.bvar 2)) (.bvar 1) (.bvar 0))
      (.app (.app (.bvar 0) (.bvar 3)) (.bvar 2))
      (.app (.app (.bvar 4) (.bvar 3)) (successor (.bvar 2))) := by
  have hctx := context_wf nat zeroLookup succLookup
  have unfolded := unfold_rule nat zeroLookup succLookup casesLookup ordered hctx name definition
    (u := .param 0) (m := .bvar 4) (a := .bvar 3) (n := successor (.bvar 2))
    (z := .bvar 1) (s := .bvar 0)
    (by decide) (by beta_type) (by beta_type) (by beta_type) (by beta_type) (by beta_type)
  have reduced := NatCasesReduction.succ_rule nat zeroLookup succLookup recLookup ordered hctx
    casesEquation recEquation (m := caseMotive (.bvar 4) (.bvar 3)) (n := .bvar 2)
    (z := .app (.bvar 1) (.bvar 3)) (s := caseBranch (.bvar 0) (.bvar 3))
    (by beta_type) (by beta_type) (by beta_type) (by beta_type)
  have typed := convert_eq reduced
    (VEnv.IsDefEq.beta (B := .sort (.param 0)) (by beta_type) (by beta_type))
  exact unfolded.trans (typed.trans
    (VEnv.IsDefEq.beta (B := .app (.app (.bvar 5) (.bvar 4)) (successor (.bvar 0)))
      (by beta_type) (by beta_type)))

include nat zeroLookup succLookup recLookup casesLookup in
/-- The zero matcher case returns the supplied zero branch at the first operand. -/
theorem zero_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m a z s : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (name : Lean.Name) (definition : env.defeqs (equation name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.zeroEquation)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.forallE number (.sort u))))
    (ha : env.HasType U Γ a number) (hz : env.HasType U Γ z (zeroType m))
    (hs : env.HasType U Γ s (succType m)) :
    env.IsDefEq U Γ (call u name m a zero z s) (.app z a) (.app (.app m a) zero) := by
  have source := zero_open nat zeroLookup succLookup recLookup casesLookup
    ordered name definition casesEquation recEquation
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have args := arguments_typed nat zeroLookup succLookup hu hm ha
    (show env.HasType U Γ zero number from VEnv.HasType.const zeroLookup (by simp) rfl) hz hs
  have out := (source.instL levels).subst ordered args contextWF
  simpa [call, zero, arguments, VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

include nat zeroLookup succLookup recLookup casesLookup in
/-- The successor matcher case also receives the predecessor of the second operand. -/
theorem succ_rule {U : Nat} {Γ : List VExpr} {u : VLevel} {m a n z s : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (name : Lean.Name) (definition : env.defeqs (equation name))
    (casesEquation : env.defeqs NatRecursorDefinitions.casesOn.toDefEq)
    (recEquation : env.defeqs NatAdmission.succEquation)
    (hu : u.WF U) (hm : env.HasType U Γ m (.forallE number (.forallE number (.sort u))))
    (ha : env.HasType U Γ a number) (hn : env.HasType U Γ n number)
    (hz : env.HasType U Γ z (zeroType m)) (hs : env.HasType U Γ s (succType m)) :
    env.IsDefEq U Γ (call u name m a (successor n) z s) (.app (.app s a) n)
      (.app (.app m a) (successor n)) := by
  have source := succ_open nat zeroLookup succLookup recLookup casesLookup
    ordered name definition casesEquation recEquation
  have levels : ∀ l ∈ [u], l.WF U := by simpa using hu
  have out := (source.instL levels).subst ordered
    (arguments_typed nat zeroLookup succLookup hu hm ha hn hz hs) contextWF
  simpa [call, successor, arguments, VExpr.instL, VLevel.inst, VExpr.subst, VExpr.Subst.cons] using out

end VibeMath.Research.NatMatcherReduction
