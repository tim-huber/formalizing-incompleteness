import Lean4Lean.Theory.Typing.Meta
import Lean4Lean.Theory.VDecl

/-!
# Generated admission for one-field, nonrecursive wrappers

The supported shape is `Wrap (A : Sort u) : Sort (max 1 u)` with one constructor
`mk : A → Wrap A`. Both names are data; the recursor name is derived from the
type name. Every header and the dependent computation equation are generated,
rather than accepting an arbitrary recursor from a caller.

This establishes well-typedness and preservation of environment ordering for
the restricted shape. It is not general inductive admission, a consistency
proof. `SafeAdmission.Step` uses this generator for its restricted inductive branch.
-/

open Lean4Lean

namespace VibeMath.Research.WrapperAdmission

/-- Names chosen for the wrapper. Occupied names are rejected, not silently renamed. -/
structure Names where
  /-- The newly declared type constructor. -/
  typeName : Lean.Name
  /-- Its sole value constructor. -/
  ctorName : Lean.Name
  deriving DecidableEq

/-- Lean's recursor naming convention for a single inductive type. -/
def Names.recName (n : Names) : Lean.Name := .str n.typeName "rec"

/-- Apply the wrapper type at universe `u` to its field type `A`. -/
def carrier (n : Names) (u : VLevel) (A : VExpr) : VExpr :=
  .app (.const n.typeName [u]) A

/-- Apply the sole constructor to its field type and value. -/
def construct (n : Names) (u : VLevel) (A a : VExpr) : VExpr :=
  .app (.app (.const n.ctorName [u]) A) a

/-- The wrapper type's header, taking `Sort u` into `Sort (max 1 u)`. -/
def typeHeader : VConstant :=
  ⟨1, .forallE (.sort (.param 0)) (.sort (.max (.succ .zero) (.param 0)))⟩

/-- The constructor header `∀ A : Sort u, A → Wrap A`. -/
def ctorHeader (n : Names) : VConstant :=
  ⟨1, .forallE (.sort (.param 0))
    (.forallE (.bvar 0) (carrier n (.param 0) (.bvar 1)))⟩

/-- The motive's type after binding the field type. The recursor's result
universe is parameter zero; the field universe is parameter one. -/
def motiveType (n : Names) : VExpr :=
  .forallE (carrier n (.param 1) (.bvar 0)) (.sort (.param 0))

/-- The minor premise after binding the type and motive: `∀ a : A, motive (mk A a)`. -/
def minorType (n : Names) : VExpr :=
  .forallE (.bvar 1)
    (.app (.bvar 1) (construct n (.param 1) (.bvar 2) (.bvar 0)))

/-- The dependent recursor header: field type, motive, constructor branch, and major premise. -/
def recHeader (n : Names) : VConstant :=
  ⟨2, .forallE (.sort (.param 1)) (.forallE (motiveType n)
    (.forallE (minorType n) (.forallE (carrier n (.param 1) (.bvar 2))
      (.app (.bvar 2) (.bvar 0)))))⟩

/-- Abstract the type, motive, branch, and field. The body's newest-first context
is field at index zero, branch at one, motive at two, and type at three. -/
def ruleLambdas (n : Names) (body : VExpr) : VExpr :=
  .lam (.sort (.param 1)) (.lam (motiveType n)
    (.lam (minorType n) (.lam (.bvar 2) body)))

/-- The recursor at `mk A a` reduces to the supplied branch applied to `a`.
Both sides are closed lambda terms at the generated dependent function type. -/
def equation (n : Names) : VDefEq :=
  ⟨2,
    ruleLambdas n
      (.app (.app (.app (.app (.const n.recName [.param 0, .param 1]) (.bvar 3))
        (.bvar 2)) (.bvar 1)) (construct n (.param 1) (.bvar 3) (.bvar 0))),
    ruleLambdas n (.app (.bvar 1) (.bvar 0)),
    .forallE (.sort (.param 1)) (.forallE (motiveType n)
      (.forallE (minorType n) (.forallE (.bvar 2)
        (.app (.bvar 2) (construct n (.param 1) (.bvar 3) (.bvar 0))))))⟩

/-- The actual inductive declaration: one universe, one type parameter, no indices,
and one constructor with one nonrecursive field. -/
def declaration (n : Names) : VInductDecl :=
  { uvars := 1, nparams := 1, types := [
    { name := n.typeName, uvars := 1, type := typeHeader.type, ctors := [
      { name := n.ctorName, uvars := 1, type := (ctorHeader n).type }] }] }

/-- Add the three generated headers and then the computation equation. Occupied
names cause failure, including collisions within the generated package. -/
def add (env : VEnv) (n : Names) : Option VEnv := do
  let env ← env.addConst n.typeName typeHeader
  let env ← env.addConst n.ctorName (ctorHeader n)
  let env ← env.addConst n.recName (recHeader n)
  return env.addDefEq (equation n)

/-- Prove generated typing judgments by the primitive rules. Unlike upstream
`type_tac`, reduce universe side conditions before checking their decisions, so
symbolic declaration names do not obstruct closed arithmetic checks. -/
syntax (name := wrapperType) "wrapper_type" : tactic
macro_rules | `(tactic| wrapper_type) => `(tactic|
  first
  | refine VEnv.HasType.forallE (u := ?_) (v := ?_) ?_ ?_ <;>
      [skip; skip; wrapper_type; wrapper_type]
  | refine VEnv.HasType.sort ?_; exact of_decide_eq_true rfl
  | refine VEnv.HasType.bvar ?_; lookup_tac
  | refine VEnv.HasType.app' (A := ?_) (B := ?_) ?_ ?_ ?_ <;>
      [skip; skip; wrapper_type; wrapper_type; exact rfl]
  | refine VEnv.HasType.const' (ci := ?_) ?_ ?_ ?_ ?_ <;>
      [skip; assumption; exact of_decide_eq_true rfl; exact of_decide_eq_true rfl; exact rfl]
  | refine VEnv.HasType.lam (u := ?_) ?_ ?_ <;> [skip; wrapper_type; wrapper_type])

/-- Every generated header and both sides of the equation are well typed. No
caller-supplied typing or recursor-soundness premise is required. -/
theorem ordered {env env' : VEnv} (n : Names) (henv : env.Ordered) :
    add env n = some env' → env'.Ordered := by
  refine VEnv.with_addConst (cis := []) (hcis := ⟨⟩) henv
    (fun _ => ⟨_, by wrapper_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨carrier, _⟩ => ⟨_, by wrapper_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨ctor, carrier, _⟩ => ⟨_, by wrapper_type⟩) fun henv => ?_
  rintro ⟨recursor, ctor, carrier, _⟩ ⟨⟩
  exact .defeq henv ⟨by wrapper_type, by wrapper_type⟩

/-- Successful admission retains every original constant and equation. -/
theorem monotone {env env' : VEnv} {n : Names} (h : add env n = some env') : env ≤ env' := by
  unfold add at h
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact VEnv.LE.trans (VEnv.addConst_le h₁)
    (VEnv.LE.trans (VEnv.addConst_le h₂)
      (VEnv.LE.trans (VEnv.addConst_le h₃) VEnv.addDefEq_le))

end VibeMath.Research.WrapperAdmission
