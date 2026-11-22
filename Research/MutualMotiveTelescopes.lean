import Research.DependentConstructorTyping

/-! Generate all motives of an arbitrary indexed mutual block.
Each family is already applied to its shared parameters in the surrounding
context. Its indices may have arbitrary dependent types. Motive binders follow
declaration order and correctly weaken every later family's interface.
Elimination-universe permission remains a separate declaration obligation.
-/

open Lean4Lean

namespace VibeMath.Research.MutualRecursors

open DependentTelescope DependentArguments

/-- An indexed family after supplying the block's shared parameters. -/
structure Family where
  /-- The declared family name. -/
  name : Lean.Name
  /-- Dependent index telescope, after shared parameters. -/
  indices : List VExpr
  /-- Family constant applied to those parameters. -/
  expr : VExpr
  /-- Resulting family's universe. -/
  level : VLevel

/-- Ordinary typing of the indexed family interface. -/
def Family.Typed (env : VEnv) (U : Nat) (Γ : List VExpr) (f : Family) : Prop :=
  env.HasType U Γ f.expr (foralls f.indices (.sort f.level))

/-- The motive type after the preceding motive binders. -/
def Family.motive (f : Family) (v : VLevel) (depth : Nat) : VExpr :=
  motiveType (DependentTelescope.lift depth 0 f.indices) (f.expr.liftN depth) v

/-- Generate one motive binder for every family, in native mutual-block order. -/
def motives (v : VLevel) : List Family → Nat → List VExpr
  | [], _ => []
  | f :: fs, depth => f.motive v depth :: motives v fs (depth + 1)

theorem motives_length (v : VLevel) (fs : List Family) (depth : Nat) :
    (motives v fs depth).length = fs.length := by
  induction fs generalizing depth <;> simp [motives, *]

/-- The generated motive binds all dependent indices and its major premise. -/
theorem Family.motive_typed {env : VEnv} {U depth : Nat} {Γ Γ' : List VExpr} {f : Family} {v : VLevel}
    (henv : env.Ordered) (hΓ' : OnCtx Γ' (env.IsType U))
    (W : Ctx.LiftN depth 0 Γ Γ') (hf : f.Typed env U Γ) (hv : v.WF U) :
    env.IsType U Γ' (f.motive v depth) := by
  have hf' := hf.weakN henv W
  simp only [foralls_lift, VExpr.liftN] at hf'
  have hw := (foralls_inversion henv (hf'.isType henv hΓ')).1
  apply foralls_typed hw
  exact ⟨_, VEnv.HasType.forallE (applyFresh_typed henv hf') (VEnv.HasType.sort hv)⟩

/-- Motive generation preserves well-formedness for any number of mutually indexed families. -/
theorem motives_typed_from {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) (v : VLevel) (hv : v.WF U) (fs : List Family)
    (hf : ∀ f ∈ fs, f.Typed env U Γ) (Γ' : List VExpr) (depth : Nat)
    (hΓ' : OnCtx Γ' (env.IsType U)) (W : Ctx.LiftN depth 0 Γ Γ') :
    WellFormed env U Γ' (motives v fs depth) := by
  induction fs generalizing Γ' depth with
  | nil => trivial
  | cons f fs ih =>
    have hA := f.motive_typed henv hΓ' W (hf f (List.mem_cons_self ..)) hv
    refine ⟨hA, ?_⟩
    exact ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) _ (depth + 1) ⟨hΓ', hA⟩
      (Ctx.LiftN.comp (Nat.le_refl 0) (Nat.zero_le depth) W .one)

/-- The full motive telescope is typed from the actual family interfaces and chosen universe.
This typing theorem does not grant permission for large elimination from Prop. -/
theorem motives_wellFormed {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) (hΓ : OnCtx Γ (env.IsType U)) (v : VLevel) (hv : v.WF U)
    (fs : List Family) (hf : ∀ f ∈ fs, f.Typed env U Γ) :
    WellFormed env U Γ (motives v fs 0) :=
  motives_typed_from henv v hv fs hf Γ 0 hΓ (.zero [])

end VibeMath.Research.MutualRecursors
