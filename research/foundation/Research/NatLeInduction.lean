import Research.NatOrderProofs
import Research.BetaTypeTactic

/-!
# A reusable order-induction rule

The native dependent recursor carries an inequality proof in its motive. Most
arithmetic uses a predicate of the upper endpoint alone. This checked wrapper
performs the two motive beta conversions once for all such proofs.
-/

open Lean4Lean

namespace VibeMath.Research.NatLeInduction

open NativeDeclarationData NatOrderProofs BetaTyping

/-- Induct on a non-strict inequality using a predicate of its upper endpoint. -/
theorem induction (n : Nat) (p : Nat → Prop) (base : p n)
    (step : ∀ k, Nat.le n k → p k → p (Nat.succ k)) (m : Nat) (h : Nat.le n m) : p m :=
  @Nat.le.rec n (fun m _ => p m) base @step m h

/-- Exported syntax still requires the separate modeled header and body proofs below. -/
def declaration : VDefVal := nativeTheorem% VibeMath.Research.NatLeInduction.induction

/-- The type of the endpoint predicate. -/
def predicateType : VExpr := .forallE number (.sort .zero)
/-- The induction step, in the context of the base case, predicate, and lower bound. -/
def stepType : VExpr := .forallE number (.forallE (le (.bvar 3) (.bvar 0))
  (.forallE (.app (.bvar 3) (.bvar 1)) (.app (.bvar 4) (successor (.bvar 2)))))
/-- Newest-first context: inequality, upper bound, step, base case, predicate, lower bound. -/
def context : List VExpr :=
  [le (.bvar 4) (.bvar 0), number, stepType, .app (.bvar 0) (.bvar 1), predicateType, number]
/-- Ignore the recursor's inequality argument and apply the endpoint predicate. -/
def motive : VExpr := .lam number (.lam (le (.bvar 6) (.bvar 0)) (.app (.bvar 6) (.bvar 1)))

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (reflLookup : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (stepLookup : env.constants ``Nat.le.step = some NatLeAdmission.stepConstant)
    (recLookup : env.constants ``Nat.le.rec = some NatLeAdmission.recConstant)

include nat succ leLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include leLookup in
private theorem motive_beta (ordered : env.Ordered) {k h : VExpr}
    (hk : env.HasType 0 context k number) (hh : env.HasType 0 context h (le (.bvar 5) k)) :
    env.IsDefEq 0 context (.app (.app motive k) h) (.app (.bvar 4) k) (.sort .zero) := by
  have hb : env.HasType 0 (number :: context)
      (.lam (le (.bvar 6) (.bvar 0)) (.app (.bvar 6) (.bvar 1)))
      (.forallE (le (.bvar 6) (.bvar 0)) (.sort .zero)) := by beta_type
  have first : env.IsDefEq 0 context (.app motive k)
      (.lam (le (.bvar 5) k) (.app (.bvar 5) k.lift))
      (.forallE (le (.bvar 5) k) (.sort .zero)) := by
    simpa [motive, le, number, LeanSyntax.binary, VExpr.inst, VExpr.inst_lift, VExpr.lift, VExpr.liftN, liftVar] using
      VEnv.IsDefEq.beta hb hk
  refine (VEnv.IsDefEq.appDF first hh).trans ?_
  have hp : env.HasType 0 (le (.bvar 5) k :: context) (.bvar 5) predicateType := by beta_type
  have happ : env.HasType 0 (le (.bvar 5) k :: context)
      (.app (.bvar 5) k.lift) (.sort .zero) :=
    VEnv.HasType.app hp (hk.weak ordered)
  simpa [VExpr.inst, VExpr.instVar, VExpr.inst_lift] using VEnv.IsDefEq.beta happ hh

/-- The recursor's dependent minor-premise type before motive reduction. -/
def recStepType : VExpr := .forallE number (.forallE (le (.bvar 6) (.bvar 0))
  (.forallE (.app (.app motive.lift.lift (.bvar 1)) (.bvar 0))
    (.app (.app (motive.liftN 3) (successor (.bvar 2)))
      (.app (.app (.app (.const ``Nat.le.step []) (.bvar 8)) (.bvar 2)) (.bvar 1)))))

include nat succ leLookup stepLookup in
private theorem step_typed : env.HasType 0 context (.bvar 2) recStepType := by
  have raw : env.HasType 0 context (.bvar 2)
      (.forallE number (.forallE (le (.bvar 6) (.bvar 0))
        (.forallE (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (successor (.bvar 2)))))) := by
    beta_type
  refine convert (u := .zero) raw ?_
  refine forall_prop_eq (u := .succ .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) (by beta_type) ?_
  refine forall_prop_eq (u := .zero) (by decide) ?_ ?_
  · apply VEnv.IsDefEq.symm
    have first : env.IsDefEq 0 (le (.bvar 6) (.bvar 0) :: number :: context)
        (.app motive.lift.lift (.bvar 1))
        (.lam (le (.bvar 7) (.bvar 1)) (.app (.bvar 7) (.bvar 2)))
        (.forallE (le (.bvar 7) (.bvar 1)) (.sort .zero)) := by
      refine VEnv.IsDefEq.beta
        (B := .forallE (le (.bvar 8) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> beta_type
    refine (VEnv.IsDefEq.appDF first (by beta_type)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type
  · apply VEnv.IsDefEq.symm
    have first : env.IsDefEq 0
        (.app (.bvar 6) (.bvar 1) :: le (.bvar 6) (.bvar 0) :: number :: context)
        (.app (motive.liftN 3) (successor (.bvar 2)))
        (.lam (le (.bvar 8) (successor (.bvar 2)))
          (.app (.bvar 8) (successor (.bvar 3))))
        (.forallE (le (.bvar 8) (successor (.bvar 2))) (.sort .zero)) := by
      refine VEnv.IsDefEq.beta
        (B := .forallE (le (.bvar 9) (.bvar 0)) (.sort .zero)) ?_ ?_ <;> beta_type
    refine (VEnv.IsDefEq.appDF first (by beta_type)).trans ?_
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> beta_type

include nat succ leLookup reflLookup stepLookup recLookup in
theorem body (ordered : env.Ordered) :
    env.HasType declaration.uvars [] declaration.value declaration.type := by
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  refine VEnv.HasType.lam (by beta_type) ?_
  have hc : env.HasType 0 context (.const ``Nat.le.rec [])
      (NatLeAdmission.recConstant.type.instL []) := by beta_type
  have hn := VEnv.HasType.app (a := .bvar 5) hc (by beta_type)
  have hm := VEnv.HasType.app (a := motive) hn (by beta_type)
  have hz := VEnv.HasType.app (a := .bvar 3) hm
    (convert (by beta_type) (motive_beta leLookup ordered (by beta_type) (by beta_type)).symm)
  have hs := VEnv.HasType.app hz (step_typed nat succ leLookup stepLookup)
  have hk := VEnv.HasType.app (a := .bvar 1) hs (by beta_type)
  have hh := VEnv.HasType.app (a := .bvar 0) hk (by beta_type)
  exact convert hh (motive_beta leLookup ordered (by beta_type) (by beta_type))

end VibeMath.Research.NatLeInduction
