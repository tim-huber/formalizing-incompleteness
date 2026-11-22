import Research.PolynomialHeaderRenaming

/-! Renaming the complete polynomial computation equations, including every recursive call. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialRenaming

open PolynomialConstructors PolynomialRecursors PolynomialFields PolynomialEquations GeneratedEquations

/-- Rename all components of a generated equation body uniformly. -/
def body (ρ : Lean.Name → Lean.Name) (b : Body) : Body :=
  ⟨ConstantRenaming.expr ρ b.lhs, ConstantRenaming.expr ρ b.rhs, ConstantRenaming.expr ρ b.type⟩

variable (ρ : Lean.Name → Lean.Name)

theorem body_bind (b : Body) (A : VExpr) :
    body ρ (b.bind A) = (body ρ b).bind (ConstantRenaming.expr ρ A) := rfl

theorem body_close (b : Body) (U : Nat) :
    ConstantRenaming.equation ρ (b.close U) = (body ρ b).close U := rfl

theorem apply_hypotheses (rec branch : VExpr) (tails : List VExpr) :
    ConstantRenaming.expr ρ (applyHypotheses rec branch tails) =
      applyHypotheses (ConstantRenaming.expr ρ rec) (ConstantRenaming.expr ρ branch)
        (tails.map (ConstantRenaming.expr ρ)) := by
  induction tails generalizing branch <;>
    simp only [applyHypotheses, List.map_nil, List.map_cons, *, ConstantRenaming.expr]

theorem result_type (name : Lean.Name) (u : VLevel) (fs : List Field) (A m ctor : VExpr) :
    ConstantRenaming.expr ρ (resultType name u fs A m ctor) =
      resultType (ρ name) u fs (ConstantRenaming.expr ρ A) (ConstantRenaming.expr ρ m)
        (ConstantRenaming.expr ρ ctor) := by
  induction fs generalizing A m ctor <;>
    simp only [resultType, ConstantRenaming.expr, field, *, VExpr.lift, ConstantRenaming.liftN]

theorem left (name : Lean.Name) (u : VLevel) (fs : List Field) (A ctor rec : VExpr) :
    ConstantRenaming.expr ρ (PolynomialFields.left name u fs A ctor rec) =
      PolynomialFields.left (ρ name) u fs (ConstantRenaming.expr ρ A)
        (ConstantRenaming.expr ρ ctor) (ConstantRenaming.expr ρ rec) := by
  induction fs generalizing A ctor rec <;>
    simp only [PolynomialFields.left, ConstantRenaming.expr, field, *,
      VExpr.lift, ConstantRenaming.liftN]

theorem right (name : Lean.Name) (u : VLevel) (fs : List Field) (A branch rec : VExpr)
    (tails : List VExpr) :
    ConstantRenaming.expr ρ (PolynomialFields.right name u fs A branch rec tails) =
      PolynomialFields.right (ρ name) u fs (ConstantRenaming.expr ρ A)
        (ConstantRenaming.expr ρ branch) (ConstantRenaming.expr ρ rec)
        (tails.map (ConstantRenaming.expr ρ)) := by
  induction fs generalizing A branch rec tails with
  | nil => exact apply_hypotheses ρ rec branch tails
  | cons f fs ih =>
    cases f <;> simp only [PolynomialFields.right, ConstantRenaming.expr, field, ih, lifts,
      List.map_append, List.map_cons, List.map_nil, VExpr.lift, ConstantRenaming.liftN]

theorem fields (name : Lean.Name) (u : VLevel) (c : Constructor) (A m branch rec : VExpr) :
    body ρ (PolynomialEquations.fields name u c A m branch rec) =
      PolynomialEquations.fields (ρ name) u (constructor ρ c) (ConstantRenaming.expr ρ A)
        (ConstantRenaming.expr ρ m) (ConstantRenaming.expr ρ branch) (ConstantRenaming.expr ρ rec) := by
  simp only [body, PolynomialEquations.fields, left, right, result_type,
    ConstantRenaming.expr, constructor, List.map_nil]

theorem remaining (name : Lean.Name) (u : VLevel) (selected : Constructor)
    (cs : List Constructor) (A m branch rec : VExpr) :
    body ρ (PolynomialEquations.remaining name u selected cs A m branch rec) =
      PolynomialEquations.remaining (ρ name) u (constructor ρ selected) (cs.map (constructor ρ))
        (ConstantRenaming.expr ρ A) (ConstantRenaming.expr ρ m)
        (ConstantRenaming.expr ρ branch) (ConstantRenaming.expr ρ rec) := by
  induction cs generalizing A m branch rec <;>
    simp only [PolynomialEquations.remaining, List.map_nil, List.map_cons, body_bind,
      fields, *, minor, VExpr.lift, ConstantRenaming.liftN, ConstantRenaming.expr]

theorem bodies (name : Lean.Name) (u : VLevel) (cs : List Constructor) (A m rec : VExpr) :
    (PolynomialEquations.bodies name u cs A m rec).map (body ρ) =
      PolynomialEquations.bodies (ρ name) u (cs.map (constructor ρ))
        (ConstantRenaming.expr ρ A) (ConstantRenaming.expr ρ m) (ConstantRenaming.expr ρ rec) := by
  induction cs generalizing A m rec with
  | nil => rfl
  | cons c cs ih =>
    simp only [PolynomialEquations.bodies, List.map_cons, List.map_map, Function.comp_def,
      body_bind, remaining, minor, VExpr.lift, ConstantRenaming.liftN, ConstantRenaming.expr]
    have ht := ih A.lift m.lift (.app rec.lift (.bvar 0))
    simp only [VExpr.lift, ConstantRenaming.expr, ConstantRenaming.liftN] at ht
    rw [← ht]
    simp only [List.map_map, Function.comp_def]

theorem recursor_start (name : Lean.Name) (hr : ρ (.str name "rec") = .str (ρ name) "rec") :
    ConstantRenaming.expr ρ (recursorStart name) = recursorStart (ρ name) := by
  simp only [recursorStart, ConstantRenaming.expr, hr]

/-- Every complete equation is transported, assuming the derived recursor name is respected. -/
theorem equations (name : Lean.Name) (cs : List Constructor)
    (hr : ρ (.str name "rec") = .str (ρ name) "rec") :
    (PolynomialEquations.equations name cs).map (ConstantRenaming.equation ρ) =
      PolynomialEquations.equations (ρ name) (cs.map (constructor ρ)) := by
  simp only [PolynomialEquations.equations, List.map_map, Function.comp_def,
    body_close, body_bind, motive, ConstantRenaming.expr]
  have hb := bodies ρ name (.param 1) cs (.bvar 1) (.bvar 0) (recursorStart name)
  rw [recursor_start ρ name hr] at hb
  simp only [ConstantRenaming.expr] at hb
  rw [← hb]
  simp only [List.map_map, Function.comp_def]

end VibeMath.Research.PolynomialRenaming
