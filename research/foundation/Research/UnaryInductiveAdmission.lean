import Research.GeneratedPackage
import Research.GeneratedTyping
import Lean4Lean.Theory.VDecl

/-!
# Generated admission for a recursive unary inductive

The schema is `T : Type` with `zero : T` and `succ : T → T`, under arbitrary
names. Its dependent recursor supplies an induction hypothesis at the recursive
field, and its successor equation uses a recursive call on that field.
All generated declarations and both equations are proved typed. This is a
restricted strictly positive schema, not general inductive admission.
-/

open Lean4Lean

namespace VibeMath.Research.UnaryInductiveAdmission

/-- Explicit names for the type and its two constructors, in declaration order. -/
structure Names where
  /-- The new inductive type. -/
  typeName : Lean.Name
  /-- The constructor with no fields. -/
  zeroName : Lean.Name
  /-- The constructor with one recursive field. -/
  succName : Lean.Name
  deriving DecidableEq

/-- The generated recursor uses the type's standard `.rec` suffix. -/
def Names.recName (n : Names) : Lean.Name := .str n.typeName "rec"

/-- The declared type has no universe parameters. -/
def carrier (n : Names) : VExpr := .const n.typeName []

/-- The nullary constructor expression. -/
def zero (n : Names) : VExpr := .const n.zeroName []

/-- Apply the recursive constructor to its predecessor. -/
def succ (n : Names) (a : VExpr) : VExpr := .app (.const n.succName []) a

/-- The type constructor inhabits `Type`. -/
def typeHeader : VConstant := ⟨0, .sort (.succ .zero)⟩

/-- The nullary constructor inhabits the new type. -/
def zeroHeader (n : Names) : VConstant := ⟨0, carrier n⟩

/-- The successor takes exactly one positive recursive argument. -/
def succHeader (n : Names) : VConstant := ⟨0, .forallE (carrier n) (carrier n)⟩

/-- The recursor motive is an arbitrary universe-valued family over the new type. -/
def motiveType (n : Names) : VExpr := .forallE (carrier n) (.sort (.param 0))

/-- The base case after binding the motive. -/
def zeroPremise (n : Names) : VExpr := .app (.bvar 0) (zero n)

/-- After the motive and base case, the step receives a predecessor and its
induction hypothesis and returns the motive at the successor. -/
def stepPremise (n : Names) : VExpr :=
  .forallE (carrier n) (.forallE (.app (.bvar 2) (.bvar 0))
    (.app (.bvar 3) (succ n (.bvar 1))))

/-- Quantify the motive and both constructor cases, followed by the supplied result type. -/
def premises (n : Names) (body : VExpr) : VExpr :=
  .forallE (motiveType n) (.forallE (zeroPremise n) (.forallE (stepPremise n) body))

/-- Abstract the motive and both constructor cases; the resulting context is
step at index zero, base case at one, and motive at two. -/
def premiseLambdas (n : Names) (body : VExpr) : VExpr :=
  .lam (motiveType n) (.lam (zeroPremise n) (.lam (stepPremise n) body))

/-- Apply the generated recursor to a motive, base case, step case, and major argument. -/
def recursor (n : Names) (m z s a : VExpr) : VExpr :=
  .app (.app (.app (.app (.const n.recName [.param 0]) m) z) s) a

/-- The full dependent induction principle for the declared type. -/
def recHeader (n : Names) : VConstant :=
  ⟨1, premises n (.forallE (carrier n) (.app (.bvar 3) (.bvar 0)))⟩

/-- At the nullary constructor, the recursor returns the supplied base case. -/
def zeroEquation (n : Names) : VDefEq :=
  ⟨1,
    premiseLambdas n (recursor n (.bvar 2) (.bvar 1) (.bvar 0) (zero n)),
    premiseLambdas n (.bvar 1), premises n (.app (.bvar 2) (zero n))⟩

/-- At a successor, the induction hypothesis is the recursor applied to the
strictly smaller constructor field. Both sides are explicit closed lambda terms. -/
def succEquation (n : Names) : VDefEq :=
  ⟨1,
    premiseLambdas n (.lam (carrier n)
      (recursor n (.bvar 3) (.bvar 2) (.bvar 1) (succ n (.bvar 0)))),
    premiseLambdas n (.lam (carrier n)
      (.app (.app (.bvar 1) (.bvar 0))
        (recursor n (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))),
    premises n (.forallE (carrier n) (.app (.bvar 3) (succ n (.bvar 0))))⟩

/-- The exact supported declaration has no parameters, indices, or mutual types. -/
def declaration (n : Names) : VInductDecl :=
  { uvars := 0, nparams := 0, types := [
    { name := n.typeName, uvars := 0, type := typeHeader.type, ctors := [
      { name := n.zeroName, uvars := 0, type := (zeroHeader n).type },
      { name := n.succName, uvars := 0, type := (succHeader n).type }] }] }

/-- The complete generated package in dependency and equation order. -/
def package (n : Names) : GeneratedPackage.Package :=
  ⟨[(n.typeName, typeHeader), (n.zeroName, zeroHeader n),
    (n.succName, succHeader n), (n.recName, recHeader n)],
    [zeroEquation n, succEquation n]⟩

/-- Insert the four headers and two computation equations, rejecting occupied names. -/
def add (env : VEnv) (n : Names) : Option VEnv := do
  let env ← env.addConst n.typeName typeHeader
  let env ← env.addConst n.zeroName (zeroHeader n)
  let env ← env.addConst n.succName (succHeader n)
  let env ← env.addConst n.recName (recHeader n)
  return (env.addDefEq (zeroEquation n)).addDefEq (succEquation n)

/-- The explicit insertion sequence is the shared generated-package operation. -/
theorem add_eq_package (env : VEnv) (n : Names) :
    add env n = GeneratedPackage.add env (package n) := by
  simp [add, package, GeneratedPackage.add, GeneratedPackage.addHeaders,
    GeneratedPackage.addEquations, Option.map_eq_bind, Function.comp_def, Option.bind_assoc]

/-- Successful insertion retains all existing observations. -/
theorem monotone {env env' : VEnv} {n : Names} (h : add env n = some env') : env ≤ env' :=
  GeneratedPackage.monotone ((add_eq_package env n).symm ▸ h)

/-- The generated recursive package preserves ordering without requiring a caller
to supply its header, induction-principle, or computation-equation typing proofs. -/
theorem ordered {env env' : VEnv} (n : Names) (henv : env.Ordered) :
    add env n = some env' → env'.Ordered := by
  refine VEnv.with_addConst (cis := []) (hcis := ⟨⟩) henv
    (fun _ => ⟨_, by generated_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨carrier, _⟩ => ⟨_, by generated_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨_, carrier, _⟩ => ⟨_, by generated_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨succ, zero, carrier, _⟩ => ⟨_, by generated_type⟩) fun henv => ?_
  rintro ⟨recursor, succ, zero, carrier, _⟩ ⟨⟩
  refine .defeq (.defeq henv ⟨?_, ?_⟩) ⟨?_, ?_⟩ <;> generated_type

end VibeMath.Research.UnaryInductiveAdmission
