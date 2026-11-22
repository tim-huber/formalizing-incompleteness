import Research.GeneratedPackage
import Research.GeneratedTyping
import Lean4Lean.Theory.VDecl

/-!
Generated admission for a parameterized recursive list family.
The parameter is an arbitrary `Type u`; the constructors have zero fields or
an element and a recursive tail. The generated dependent recursor can eliminate
into every `Sort v` and supplies an induction hypothesis for the tail.
Every header and both complete computation equations are checked in the model.
This supplies a parameterized recursive schema, not general inductive admission.
-/

open Lean4Lean

namespace VibeMath.Research.ListAdmission

/-- Explicit names of the family and its two constructors. -/
structure Names where
  /-- The parameterized type constructor. -/
  typeName : Lean.Name
  /-- The constructor with no fields. -/
  nilName : Lean.Name
  /-- The constructor taking an element and a recursive tail. -/
  consName : Lean.Name
  deriving DecidableEq

/-- Derive the recursor name from the family name. -/
def Names.recName (n : Names) : Lean.Name := .str n.typeName "rec"

/-- Apply the family at element universe `u` to the element type. -/
def carrier (n : Names) (u : VLevel) (A : VExpr) : VExpr :=
  .app (.const n.typeName [u]) A

/-- The empty constructor at a given element type. -/
def nil (n : Names) (u : VLevel) (A : VExpr) : VExpr :=
  .app (.const n.nilName [u]) A

/-- Construct a list from an element and a recursive tail. -/
def cons (n : Names) (u : VLevel) (A a tail : VExpr) : VExpr :=
  .app (.app (.app (.const n.consName [u]) A) a) tail

/-- One type parameter, with the family in the same universe as its elements. -/
def typeHeader : VConstant :=
  ⟨1, .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))⟩

/-- The empty constructor quantifies only the element type. -/
def nilHeader (n : Names) : VConstant :=
  ⟨1, .forallE (.sort (.succ (.param 0))) (carrier n (.param 0) (.bvar 0))⟩

/-- The nonempty constructor quantifies the type, element, and recursive tail. -/
def consHeader (n : Names) : VConstant :=
  ⟨1, .forallE (.sort (.succ (.param 0)))
    (.forallE (.bvar 0) (.forallE (carrier n (.param 0) (.bvar 1))
      (carrier n (.param 0) (.bvar 2))))⟩

/-- The motive after binding the element type; result universe precedes element universe. -/
def motiveType (n : Names) : VExpr :=
  .forallE (carrier n (.param 1) (.bvar 0)) (.sort (.param 0))

/-- Empty-case premise after binding the type and motive. -/
def nilPremise (n : Names) : VExpr :=
  .app (.bvar 0) (nil n (.param 1) (.bvar 1))

/-- Nonempty-case premise after type, motive, and empty case: element, tail,
tail induction hypothesis, and the motive at their constructed list. -/
def consPremise (n : Names) : VExpr :=
  .forallE (.bvar 2) (.forallE (carrier n (.param 1) (.bvar 3))
    (.forallE (.app (.bvar 3) (.bvar 0))
      (.app (.bvar 4) (cons n (.param 1) (.bvar 5) (.bvar 2) (.bvar 1)))))

/-- Bind the element type, motive, and two branches before the supplied conclusion. -/
def premises (n : Names) (body : VExpr) : VExpr :=
  .forallE (.sort (.succ (.param 1))) (.forallE (motiveType n)
    (.forallE (nilPremise n) (.forallE (consPremise n) body)))

/-- Abstract the element type, motive, and two branches. -/
def premiseLambdas (n : Names) (body : VExpr) : VExpr :=
  .lam (.sort (.succ (.param 1))) (.lam (motiveType n)
    (.lam (nilPremise n) (.lam (consPremise n) body)))

/-- Apply the recursor to the element type, motive, two branches, and major premise. -/
def recursor (n : Names) (A m z s tail : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.const n.recName [.param 0, .param 1]) A) m) z) s) tail

/-- The full universe-polymorphic dependent elimination principle. -/
def recHeader (n : Names) : VConstant :=
  ⟨2, premises n (.forallE (carrier n (.param 1) (.bvar 3))
    (.app (.bvar 3) (.bvar 0)))⟩

/-- Recursion at the empty constructor returns the empty-case premise. -/
def nilEquation (n : Names) : VDefEq :=
  ⟨2,
    premiseLambdas n (recursor n (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
      (nil n (.param 1) (.bvar 3))),
    premiseLambdas n (.bvar 1),
    premises n (.app (.bvar 2) (nil n (.param 1) (.bvar 3)))⟩

/-- Recursion at a nonempty constructor passes the recursively computed tail
result to the nonempty-case premise. Both sides are closed lambda terms. -/
def consEquation (n : Names) : VDefEq :=
  ⟨2,
    premiseLambdas n (.lam (.bvar 3) (.lam (carrier n (.param 1) (.bvar 4))
      (recursor n (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)
        (cons n (.param 1) (.bvar 5) (.bvar 1) (.bvar 0))))),
    premiseLambdas n (.lam (.bvar 3) (.lam (carrier n (.param 1) (.bvar 4))
      (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (recursor n (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 0))))),
    premises n (.forallE (.bvar 3) (.forallE (carrier n (.param 1) (.bvar 4))
      (.app (.bvar 4) (cons n (.param 1) (.bvar 5) (.bvar 1) (.bvar 0)))))⟩

/-- The exact declaration has one universe, one parameter, and no indices or mutual types. -/
def declaration (n : Names) : VInductDecl :=
  { uvars := 1, nparams := 1, types := [
    { name := n.typeName, uvars := 1, type := typeHeader.type, ctors := [
      { name := n.nilName, uvars := 1, type := (nilHeader n).type },
      { name := n.consName, uvars := 1, type := (consHeader n).type }] }] }

/-- The four generated headers and both computation equations in dependency order. -/
def package (n : Names) : GeneratedPackage.Package :=
  ⟨[(n.typeName, typeHeader), (n.nilName, nilHeader n),
    (n.consName, consHeader n), (n.recName, recHeader n)],
    [nilEquation n, consEquation n]⟩

/-- Install the complete package, checking freshness at each header insertion. -/
def add (env : VEnv) (n : Names) : Option VEnv := do
  let env ← env.addConst n.typeName typeHeader
  let env ← env.addConst n.nilName (nilHeader n)
  let env ← env.addConst n.consName (consHeader n)
  let env ← env.addConst n.recName (recHeader n)
  return (env.addDefEq (nilEquation n)).addDefEq (consEquation n)

/-- The explicit insertion sequence agrees with the shared package operation. -/
theorem add_eq_package (env : VEnv) (n : Names) :
    add env n = GeneratedPackage.add env (package n) := by
  simp [add, package, GeneratedPackage.add, GeneratedPackage.addHeaders,
    GeneratedPackage.addEquations, Option.map_eq_bind, Function.comp_def, Option.bind_assoc]

/-- All generated headers and both sides of both equations have modeled typing
proofs; no recursor typing premise is delegated to the caller. -/
theorem ordered {env env' : VEnv} (n : Names) (henv : env.Ordered) :
    add env n = some env' → env'.Ordered := by
  refine VEnv.with_addConst (cis := []) (hcis := ⟨⟩) henv
    (fun _ => ⟨_, by generated_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨carrier, _⟩ => ⟨_, by generated_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨nil, carrier, _⟩ => ⟨_, by generated_type⟩) fun henv => ?_
  refine VEnv.with_addConst henv
    (fun ⟨cons, nil, carrier, _⟩ => ⟨_, by generated_type⟩) fun henv => ?_
  rintro ⟨recursor, cons, nil, carrier, _⟩ ⟨⟩
  refine .defeq (.defeq henv ⟨?_, ?_⟩) ⟨?_, ?_⟩ <;> generated_type

/-- Successful installation retains all previous constants and equations. -/
theorem monotone {env env' : VEnv} {n : Names} (h : add env n = some env') : env ≤ env' :=
  GeneratedPackage.monotone ((add_eq_package _ _).symm ▸ h)

end VibeMath.Research.ListAdmission
