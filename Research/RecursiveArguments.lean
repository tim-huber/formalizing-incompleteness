import Research.DependentWeakening

/-! General dependent function-valued recursive arguments.
A recursive field may quantify arbitrary dependent domains before returning a
family at arbitrary dependent indices. This generates its induction-hypothesis
type and recursive-call lambda, with typing proofs from the indexed interface.
Positivity of the domains and indices is a separate obligation: this module
does not introduce an admission rule or permit arbitrary recursive field types.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveArguments

open DependentTelescope DependentArguments

/-- A recursive field's dependent function domains and final family indices. -/
structure Argument where
  /-- Domain `i` is in the context of all preceding domains and constructor fields. -/
  domains : List VExpr
  /-- Index expressions live under the complete function-argument telescope. -/
  indices : List VExpr

/-- Apply a weakened indexed interface to the recursive field's chosen indices. -/
def Argument.at (a : Argument) (f : VExpr) : VExpr :=
  DependentArguments.apply (f.liftN a.domains.length) a.indices

/-- The full function-valued recursive field type. -/
def Argument.type (a : Argument) (family : VExpr) : VExpr :=
  foralls a.domains (a.at family)

/-- A pointwise induction hypothesis over every function argument of the recursive field. -/
def Argument.hypothesis (a : Argument) (motive field : VExpr) : VExpr :=
  foralls a.domains (.app (a.at motive) (applyFresh a.domains field))

/-- Recurse pointwise at the correct indices and abstract all function arguments. -/
def Argument.recursiveCall (a : Argument) (rec field : VExpr) : VExpr :=
  lambdas a.domains (.app (a.at rec) (applyFresh a.domains field))

variable {env : VEnv} {U : Nat} {Γ indexDomains : List VExpr}
  {family motive rec field : VExpr} {u v : VLevel}

/-- A function-valued recursive field type is formed from its checked dependent indices. -/
theorem Argument.type_typed (a : Argument) (henv : env.Ordered)
    (hw : WellFormed env U Γ a.domains)
    (hi : Typed env U (context Γ a.domains)
      (DependentTelescope.lift a.domains.length 0 indexDomains) a.indices)
    (hf : env.HasType U Γ family (foralls indexDomains (.sort u))) :
    env.IsType U Γ (a.type family) :=
  foralls_typed hw ⟨u, family_at hi (weaken_family henv hf a.domains)⟩

/-- The generated induction hypothesis is a type for arbitrary dependent function domains and indices. -/
theorem Argument.hypothesis_typed (a : Argument) (henv : env.Ordered)
    (hw : WellFormed env U Γ a.domains)
    (hi : Typed env U (context Γ a.domains)
      (DependentTelescope.lift a.domains.length 0 indexDomains) a.indices)
    (hm : env.HasType U Γ motive (motiveType indexDomains family v))
    (hfield : env.HasType U Γ field (a.type family)) :
    env.IsType U Γ (a.hypothesis motive field) := by
  have hpoint := applyFresh_typed henv hfield
  have hmot := motive_at hi (weaken_motive henv hm a.domains)
  exact foralls_typed hw ⟨v, VEnv.HasType.app hmot hpoint⟩

/-- Each generated recursive-call lambda inhabits the corresponding pointwise induction hypothesis. -/
theorem Argument.recursiveCall_typed (a : Argument) (henv : env.Ordered)
    (hw : WellFormed env U Γ a.domains)
    (hi : Typed env U (context Γ a.domains)
      (DependentTelescope.lift a.domains.length 0 indexDomains) a.indices)
    (hr : env.HasType U Γ rec (recursorType indexDomains family motive))
    (hfield : env.HasType U Γ field (a.type family)) :
    env.HasType U Γ (a.recursiveCall rec field) (a.hypothesis motive field) := by
  have hpoint := applyFresh_typed henv hfield
  have hrec := recursor_at hi (weaken_recursor henv hr a.domains)
  exact lambdas_typed hw (fiber_apply hrec hpoint)

end VibeMath.Research.RecursiveArguments
