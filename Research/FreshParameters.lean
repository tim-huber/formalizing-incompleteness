import Research.RecursiveFieldParser
import Research.DependentBinderComputability

/-! The literal argument list of all shared parameters in their binding context. -/

open Lean4Lean

namespace VibeMath.Research.DependentTelescope

/-- Bound variables in declaration order, from oldest to newest. -/
def freshVariables : Nat → List VExpr
  | 0 => []
  | n + 1 => .bvar n :: freshVariables n

theorem freshVariables_length (n : Nat) : (freshVariables n).length = n := by
  induction n <;> simp only [freshVariables, List.length_cons, List.length_nil, *]

theorem freshVariables_eq (n : Nat) : freshVariables n = (List.range n).reverse.map VExpr.bvar := by
  induction n <;> simp [freshVariables, List.range_succ, List.reverse_append, *]

/-- Repeated fresh application is the literal application to the parameter variables. -/
theorem applyFresh_eq (ds : List VExpr) (f : VExpr) :
    applyFresh ds f = DependentArguments.apply (f.liftN ds.length) (freshVariables ds.length) := by
  induction ds generalizing f with
  | nil => simp only [applyFresh, List.length_nil, VExpr.liftN_zero, freshVariables, DependentArguments.apply]
  | cons A ds ih =>
    rw [applyFresh, ih]
    simp only [VExpr.liftN, VExpr.lift, VExpr.liftN_liftN, liftVar_base,
      freshVariables, List.length_cons, DependentArguments.apply, Nat.add_comm 1, Nat.add_zero]

/-- Parameter-variable lists are primitive recursive in the shared parameter count. -/
theorem freshVariables_primrec : Primrec freshVariables := by
  have h : Primrec (fun n => (List.range n).reverse.map VExpr.bvar) :=
    Primrec.list_map (Primrec.list_reverse.comp Primrec.list_range)
      (ComputabilityRules.bvar Primrec.snd).to₂
  exact h.of_eq fun n => (freshVariables_eq n).symm

end VibeMath.Research.DependentTelescope
