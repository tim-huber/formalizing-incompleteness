import Research.DependentArguments

/-! Weakening indexed family interfaces under arbitrary dependent constructor fields. -/

open Lean4Lean

namespace VibeMath.Research.DependentTelescope

/-- Arbitrary dependent fields extend the context by exactly their number of binders. -/
theorem context_lift (Γ domains : List VExpr) :
    Ctx.LiftN domains.length 0 Γ (context Γ domains) := by
  simpa only [context_eq_reverse, List.length_reverse] using
    Ctx.LiftN.zero (Γ := Γ) domains.reverse (h := by simp)

theorem weaken {env : VEnv} {U : Nat} {Γ : List VExpr} {e A : VExpr}
    (henv : env.Ordered) (h : env.HasType U Γ e A) (domains : List VExpr) :
    env.HasType U (context Γ domains) (e.liftN domains.length) (A.liftN domains.length) :=
  h.weakN henv (context_lift Γ domains)

/-- Fresh application depends only on the number of binders, not on their domain syntax. -/
theorem applyFresh_length (first second : List VExpr) (f : VExpr)
    (h : first.length = second.length) : applyFresh first f = applyFresh second f := by
  induction first generalizing second f with
  | nil => cases second <;> simp_all [applyFresh]
  | cons A first ih =>
    cases second with
    | nil => simp at h
    | cons B second => exact ih second _ (Nat.succ.inj h)

theorem applyFresh_lift (domains : List VExpr) (f : VExpr) (n k : Nat) :
    (applyFresh domains f).liftN n (k + domains.length) = applyFresh domains (f.liftN n k) := by
  induction domains generalizing f k with
  | nil => simp only [applyFresh, List.length_nil, Nat.add_zero]
  | cons A domains ih =>
    have hindex : k + (A :: domains).length = (k + 1) + domains.length := by simp; omega
    rw [hindex, applyFresh, ih]
    simp only [VExpr.liftN, ← VExpr.lift_liftN', liftVar_zero, applyFresh]

end VibeMath.Research.DependentTelescope

namespace VibeMath.Research.DependentArguments

open DependentTelescope

theorem fiberArrow_lift (T m : VExpr) (n k : Nat) :
    (fiberArrow T m).liftN n k = fiberArrow (T.liftN n k) (m.liftN n k) := by
  simp only [fiberArrow, VExpr.liftN, ← VExpr.lift_liftN', liftVar_zero]

theorem motiveType_lift (domains : List VExpr) (family : VExpr) (v : VLevel) (n k : Nat) :
    (motiveType domains family v).liftN n k =
      motiveType (DependentTelescope.lift n k domains) (family.liftN n k) v := by
  simp only [motiveType, foralls_lift, VExpr.liftN, applyFresh_lift]
  rw [applyFresh_length domains (DependentTelescope.lift n k domains) _
    (DependentTelescope.lift_length n k domains).symm]

theorem recursorType_lift (domains : List VExpr) (family motive : VExpr) (n k : Nat) :
    (recursorType domains family motive).liftN n k =
      recursorType (DependentTelescope.lift n k domains) (family.liftN n k) (motive.liftN n k) := by
  simp only [recursorType, foralls_lift, fiberArrow_lift, applyFresh_lift]
  rw [applyFresh_length domains (DependentTelescope.lift n k domains) _
    (DependentTelescope.lift_length n k domains).symm,
    applyFresh_length domains (DependentTelescope.lift n k domains) _
      (DependentTelescope.lift_length n k domains).symm]

variable {env : VEnv} {U : Nat} {Γ indexDomains : List VExpr} {family motive rec : VExpr}
  {u v : VLevel}

theorem weaken_family (henv : env.Ordered)
    (hf : env.HasType U Γ family (foralls indexDomains (.sort u))) (fields : List VExpr) :
    env.HasType U (context Γ fields) (family.liftN fields.length)
      (foralls (DependentTelescope.lift fields.length 0 indexDomains) (.sort u)) := by
  simpa only [foralls_lift, VExpr.liftN] using weaken henv hf fields

theorem weaken_motive (henv : env.Ordered)
    (hm : env.HasType U Γ motive (motiveType indexDomains family v)) (fields : List VExpr) :
    env.HasType U (context Γ fields) (motive.liftN fields.length)
      (motiveType (DependentTelescope.lift fields.length 0 indexDomains)
        (family.liftN fields.length) v) := by
  simpa only [motiveType_lift] using weaken henv hm fields

theorem weaken_recursor (henv : env.Ordered)
    (hr : env.HasType U Γ rec (recursorType indexDomains family motive)) (fields : List VExpr) :
    env.HasType U (context Γ fields) (rec.liftN fields.length)
      (recursorType (DependentTelescope.lift fields.length 0 indexDomains)
        (family.liftN fields.length) (motive.liftN fields.length)) := by
  simpa only [recursorType_lift] using weaken henv hr fields

end VibeMath.Research.DependentArguments
