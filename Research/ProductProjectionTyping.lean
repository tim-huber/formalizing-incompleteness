import Research.ProductDefinitions
import Lean4Lean.Theory.Typing.Strong

/-! Instantiate the checked native product projection bodies at arbitrary
universes, component types, and terms in any well-formed context. -/

open Lean4Lean

namespace VibeMath.Research.ProductProjectionTyping

open ProductAdmission

/-- Form a core product at explicitly supplied component universes. -/
def product (u v : VLevel) (A B : VExpr) : VExpr := .app (.app (.const ``PProd [u, v]) A) B

/-- Substitute both component types and the pair into the projection context, placing the pair at
index zero. -/
def arguments (A B p : VExpr) : VExpr.Subst := ((VExpr.Subst.id.cons A).cons B).cons p

/-- Instantiate the first projection's expanded body at concrete universes, types, and pair. -/
def first (u v : VLevel) (A B p : VExpr) : VExpr :=
  (ProductDefinitions.fstInner.instL [u, v]).subst (arguments A B p)

/-- Instantiate the second projection's expanded body at concrete universes, types, and pair. -/
def second (u v : VLevel) (A B p : VExpr) : VExpr :=
  (ProductDefinitions.sndInner.instL [u, v]).subst (arguments A B p)

variable {env : VEnv}
    (pprod : env.constants ``PProd = some pprodConstant)
    (constructorType : env.constants ``PProd.mk = some mkConstant)
    (cases : env.constants ``PProd.casesOn = some ProductDefinitions.casesOn.toVConstant)

include pprod in
private theorem arguments_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B p : VExpr}
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U Γ B (.sort v))
    (hp : env.HasType U Γ p (product u v A B)) :
    VEnv.Ctx.SubstEq env U Γ (arguments A B p) (arguments A B p)
      (ProductDefinitions.context.map (VExpr.instL [u, v])) := by
  have hprod : env.HasType 2 [.sort (.param 1), .sort (.param 0)]
      (ProductDefinitions.product (.bvar 1) (.bvar 0))
      (.sort (.max (.max (.succ .zero) (.param 0)) (.param 1))) := by type_tac
  have levels : ∀ l ∈ [u, v], l.WF U := by simpa using And.intro hu hv
  refine .cons (.cons (.cons .nil (VEnv.HasType.sort hu) ?_) (VEnv.HasType.sort hv) ?_)
    (hprod.instL levels) ?_
  · exact hA
  · exact hB
  · simpa [VEnv.HasType, product, arguments, ProductDefinitions.product, VExpr.instL,
      VLevel.inst, VExpr.subst, VExpr.Subst.head, VExpr.Subst.tail, VExpr.Subst.cons] using hp

include pprod constructorType cases in
theorem first_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B p : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U Γ B (.sort v))
    (hp : env.HasType U Γ p (product u v A B)) : env.HasType U Γ (first u v A B p) A := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simpa using And.intro hu hv
  have h := (ProductDefinitions.fst_inner pprod constructorType cases).instL levels
  have out := h.subst ordered (arguments_typed pprod hu hv hA hB hp) contextWF
  simpa [first, VExpr.instL, VExpr.subst, arguments, VExpr.Subst.cons] using out

include pprod constructorType cases in
theorem second_typed {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B p : VExpr}
    (ordered : env.Ordered) (contextWF : OnCtx Γ (env.IsType U))
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U Γ B (.sort v))
    (hp : env.HasType U Γ p (product u v A B)) : env.HasType U Γ (second u v A B p) B := by
  have levels : ∀ l ∈ [u, v], l.WF U := by simpa using And.intro hu hv
  have h := (ProductDefinitions.snd_inner pprod constructorType cases).instL levels
  have out := h.subst ordered (arguments_typed pprod hu hv hA hB hp) contextWF
  simpa [second, VExpr.instL, VExpr.subst, arguments, VExpr.Subst.cons] using out

/-- Apply the admitted `PProd.fst` constant to explicit component types and a pair. -/
def firstCall (u v : VLevel) (A B p : VExpr) : VExpr :=
  .app (.app (.app (.const ``PProd.fst [u, v]) A) B) p

theorem first_constant_typed {env : VEnv} {U : Nat} {Γ : List VExpr} {u v : VLevel} {A B p : VExpr}
    (lookup : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant)
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.HasType U Γ B (.sort v))
    (hp : env.HasType U Γ p (product u v A B)) : env.HasType U Γ (firstCall u v A B p) A := by
  have hc : env.HasType U Γ (.const ``PProd.fst [u, v]) (ProductDefinitions.fst.type.instL [u, v]) :=
    VEnv.HasType.const lookup (by simpa using And.intro hu hv) rfl
  have hab : env.HasType U Γ (.app (.app (.const ``PProd.fst [u, v]) A) B)
      (.forallE (product u v A B) A.lift) := by
    simpa [ProductDefinitions.fst, product, VExpr.instL, VLevel.inst, VExpr.inst,
      VExpr.instVar, VExpr.inst_liftN_lo, VExpr.lift] using VEnv.HasType.app (VEnv.HasType.app hc hA) hB
  simpa [firstCall, VExpr.inst_lift] using VEnv.HasType.app hab hp

/-- Congruence of first projection when the second component type and pair change
by proved core conversion. The first component type stays fixed. -/
theorem first_congr {env : VEnv} {U : Nat} {Γ : List VExpr}
    {u v : VLevel} {A B B' p p' : VExpr}
    (lookup : env.constants ``PProd.fst = some ProductDefinitions.fst.toVConstant)
    (hu : u.WF U) (hv : v.WF U)
    (hA : env.HasType U Γ A (.sort u)) (hB : env.IsDefEq U Γ B B' (.sort v))
    (hp : env.IsDefEq U Γ p p' (product u v A B)) :
    env.IsDefEq U Γ (firstCall u v A B p) (firstCall u v A B' p') A := by
  have hc : env.HasType U Γ (.const ``PProd.fst [u, v]) (ProductDefinitions.fst.type.instL [u, v]) :=
    VEnv.HasType.const lookup (by simpa using And.intro hu hv) rfl
  have hab : env.IsDefEq U Γ (.app (.app (.const ``PProd.fst [u, v]) A) B)
      (.app (.app (.const ``PProd.fst [u, v]) A) B')
      (.forallE (product u v A B) A.lift) := by
    simpa [ProductDefinitions.fst, product, VExpr.instL, VLevel.inst, VExpr.inst,
      VExpr.instVar, VExpr.inst_liftN_lo, VExpr.lift] using
      VEnv.IsDefEq.appDF (VEnv.HasType.app hc hA) hB
  simpa [firstCall, VExpr.inst_lift] using VEnv.IsDefEq.appDF hab hp

end VibeMath.Research.ProductProjectionTyping
