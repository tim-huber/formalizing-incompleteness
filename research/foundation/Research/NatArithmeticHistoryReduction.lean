import Research.NatArithmeticHistory
import Research.NatBrecOnInstances

/-! Connect the compiled arithmetic history projection to the public recursive
call, including its expanded history type and normalized universe levels. -/

open Lean4Lean

namespace VibeMath.Research.NatArithmeticHistoryReduction

open BetaTyping NatArithmeticHistory
open NatBelowDefinition (number)

/-- Reading the latest function from a helper history recovers the public recursion result. -/
theorem projection_go {env : VEnv} (C : NatBrecOnInstances.Interface env)
    {Γ : List VExpr} {n f : VExpr} (contextWF : OnCtx Γ (env.IsType 0))
    (hn : env.HasType 0 Γ n number)
    (hf : env.HasType 0 Γ f (NatBrecOnInstances.functionType one motive)) :
    env.IsDefEq 0 Γ (projection n (NatBrecOnInstances.goCall one motive n f))
      (NatBrecOnInstances.brecCall one motive n f) arrow := by
  have hA := VEnv.HasType.app (motive_type C.nat) hn
  have hB := unfold_history C.nat C.zero C.succ C.recursor C.punit C.pprod
    C.ordered contextWF C.belowEquation hn
  have hc : env.IsDefEq 0 Γ (.const ``PProd.fst [one, historyLevel])
      (.const ``PProd.fst [one, one]) (ProductDefinitions.fst.type.instL [one, historyLevel]) :=
    .constDF C.fst (by decide) (by decide) rfl (.cons rfl (.cons rfl .nil))
  have hg := NatBrecOnInstances.go_typed C contextWF (by decide) (motive_type C.nat) hn hf
  have function : env.IsDefEq 0 Γ
      (.app (.app (.const ``PProd.fst [one, historyLevel]) (.app motive n)) (history n))
      (.app (.app (.const ``PProd.fst [one, one]) (.app motive n)) (expandedHistory n))
      (.forallE (ProductProjectionTyping.product one historyLevel (.app motive n) (history n))
        (VExpr.app motive n).lift) := by
    simpa [ProductDefinitions.fst, ProductProjectionTyping.product,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.inst_lift, VExpr.inst_liftN_lo,
      VExpr.instVar, VExpr.lift] using VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hc hA) hB
  have projected : env.IsDefEq 0 Γ
      (ProductProjectionTyping.firstCall one historyLevel (.app motive n) (history n)
        (NatBrecOnInstances.goCall one motive n f))
      (projection n (NatBrecOnInstances.goCall one motive n f)) (.app motive n) := by
    simpa [ProductProjectionTyping.firstCall, projection, VExpr.inst_lift] using
      VEnv.IsDefEq.appDF function hg
  have unfolded := NatBrecOnInstances.unfold_rule C contextWF (by decide) (motive_type C.nat) hn hf
  have beta : env.IsDefEq 0 Γ (.app motive n) arrow (.sort one) :=
    VEnv.IsDefEq.beta (arrow_type C.nat) hn
  exact (convert_eq (unfolded.trans projected) beta).symm

end VibeMath.Research.NatArithmeticHistoryReduction
