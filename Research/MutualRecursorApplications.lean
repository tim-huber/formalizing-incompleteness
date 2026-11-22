import Research.MutualHeaderPrefixes
import Research.DependentFieldLifting

/-! Apply generated recursor headers to their actual bound motives and minors. -/

open Lean4Lean

namespace VibeMath.Research

namespace DependentTelescope

theorem lift_add (ds : List VExpr) (n₁ n₂ k : Nat) :
    lift n₂ k (lift n₁ k ds) = lift (n₁ + n₂) k ds := by
  induction ds generalizing k <;> simp only [lift, VExpr.liftN'_liftN_hi, *]

end DependentTelescope

namespace MutualHeaders

open DependentTelescope DependentArguments

/-- The recursor's declared constant name and universe arguments. -/
abbrev Recursor := Lean.Name × List VLevel

/-- Apply a recursor constant to its shared parameters before binding motives. -/
def Recursor.term (r : Recursor) (f : Indexed) : VExpr :=
  DependentArguments.apply (.const r.1 r.2) f.parameters

/-- Supply the actual variables of the complete generated prefix to a recursor. -/
def recursorTerm (fs : List Indexed) (v : VLevel) (types : List VExpr) (f : Indexed)
    (r : Recursor) : VExpr := applyFresh (prefixDomains fs v types) (r.term f)

theorem Indexed.signature_add (f : Indexed) (a b : Nat) :
    (f.signature a).lift b 0 = f.signature (a + b) := by
  simp only [Indexed.signature, RecursiveFieldParser.Family.lift, List.map_map,
    Function.comp_def, VExpr.liftN_liftN]

theorem prefixDomains_length (fs : List Indexed) (v : VLevel) (types : List VExpr) :
    (prefixDomains fs v types).length = fs.length + types.length := by
  simp only [prefixDomains, List.length_append, motiveDomains_length, MinorTelescopes.domains_length]

/-- The motive variable retains its indexed type beneath all generated minor binders. -/
theorem bound_motive_typed {env : VEnv} {U : Nat} (henv : env.Ordered)
    (Γ : List VExpr) (fs : List Indexed) (v : VLevel) (types : List VExpr)
    (hn : (fs.map Indexed.name).Nodup) {f : Indexed} (hf : f ∈ fs) :
    env.HasType U (context Γ (prefixDomains fs v types))
      ((FiniteConstructorPlans.motive (table fs) f.name).liftN types.length)
      (motiveType (DependentTelescope.lift (fs.length + types.length) 0 f.indices)
        (f.signature (fs.length + types.length)).expr v) := by
  have h := weaken_motive henv (motive_typed (env := env) (U := U) Γ fs v hn hf)
    (MinorTelescopes.domains types 0)
  simpa only [prefixDomains, context_append, MinorTelescopes.domains_length,
    DependentTelescope.lift_add, ← RecursiveFieldParser.Family.expr_lift, Indexed.signature_add] using h

/-- A recursor with its generated header has the exact indexed interface required
by recursive calls after all motives and minor variables have been supplied. -/
theorem recursorTerm_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (fs : List Indexed) (v : VLevel) (types : List VExpr) (f : Indexed) (r : Recursor)
    (h : env.HasType U Γ (r.term f) (header fs v f types)) :
    env.HasType U (context Γ (prefixDomains fs v types)) (recursorTerm fs v types f r)
      (recursorType (DependentTelescope.lift (fs.length + types.length) 0 f.indices)
        (f.signature (fs.length + types.length)).expr
        ((FiniteConstructorPlans.motive (table fs) f.name).liftN types.length)) := by
  rw [header_eq_prefix] at h
  have ha := applyFresh_typed henv h
  simpa only [recursorTerm, resultType, recursorType_lift, DependentTelescope.lift_add,
    ← RecursiveFieldParser.Family.expr_lift, Indexed.signature_add] using ha

end MutualHeaders

end VibeMath.Research
