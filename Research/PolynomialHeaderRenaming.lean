import Research.PolynomialAdmission
import Research.GeneratedPackageRenaming

/-! Uniform constant renaming of arbitrary polynomial constructor and recursor headers. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialRenaming

open PolynomialConstructors PolynomialRecursors

/-- Rename the global constructor name while preserving its field description. -/
def constructor (ρ : Lean.Name → Lean.Name) (c : Constructor) : Constructor :=
  ⟨ρ c.name, c.fields⟩

variable (ρ : Lean.Name → Lean.Name)

theorem carrier (name : Lean.Name) (u : VLevel) (A : VExpr) :
    ConstantRenaming.expr ρ (PolynomialConstructors.carrier name u A) =
      PolynomialConstructors.carrier (ρ name) u (ConstantRenaming.expr ρ A) := rfl

theorem field (name : Lean.Name) (u : VLevel) (A : VExpr) (f : Field) :
    ConstantRenaming.expr ρ (fieldType name u A f) =
      fieldType (ρ name) u (ConstantRenaming.expr ρ A) f := by cases f <;> rfl

theorem telescope (name : Lean.Name) (u : VLevel) (fs : List Field) (A : VExpr) :
    ConstantRenaming.expr ρ (PolynomialConstructors.telescope name u fs A) =
      PolynomialConstructors.telescope (ρ name) u fs (ConstantRenaming.expr ρ A) := by
  induction fs generalizing A <;>
    simp only [PolynomialConstructors.telescope, ConstantRenaming.expr, field, carrier,
      *, VExpr.lift, ConstantRenaming.liftN]

theorem constructor_header (name : Lean.Name) (fs : List Field) :
    ConstantRenaming.constant ρ (constructorHeader name fs) = constructorHeader (ρ name) fs := by
  simp only [ConstantRenaming.constant, constructorHeader, ConstantRenaming.expr, telescope]

theorem motive (name : Lean.Name) (u v : VLevel) (A : VExpr) :
    ConstantRenaming.expr ρ (motiveType name u v A) =
      motiveType (ρ name) u v (ConstantRenaming.expr ρ A) := rfl

theorem hypotheses (m target : VExpr) (tails : List VExpr) :
    ConstantRenaming.expr ρ (PolynomialRecursors.hypotheses m target tails) =
      PolynomialRecursors.hypotheses (ConstantRenaming.expr ρ m) (ConstantRenaming.expr ρ target)
        (tails.map (ConstantRenaming.expr ρ)) := by
  induction tails <;> simp only [PolynomialRecursors.hypotheses, ConstantRenaming.expr,
    List.map_nil, List.map_cons, VExpr.lift, ConstantRenaming.liftN, *]

/-- Weakening all saved recursive fields commutes with global renaming. -/
theorem lifts (tails : List VExpr) :
    (tails.map VExpr.lift).map (ConstantRenaming.expr ρ) =
      (tails.map (ConstantRenaming.expr ρ)).map VExpr.lift := by
  simp only [List.map_map, Function.comp_def, VExpr.lift, ConstantRenaming.liftN]

theorem minor_aux (name : Lean.Name) (u : VLevel) (fs : List Field) (A m ctor : VExpr)
    (tails : List VExpr) :
    ConstantRenaming.expr ρ (minorAux name u fs A m ctor tails) =
      minorAux (ρ name) u fs (ConstantRenaming.expr ρ A) (ConstantRenaming.expr ρ m)
        (ConstantRenaming.expr ρ ctor) (tails.map (ConstantRenaming.expr ρ)) := by
  induction fs generalizing A m ctor tails with
  | nil => exact hypotheses ρ m ctor tails
  | cons f fs ih =>
    cases f <;> simp only [minorAux, ConstantRenaming.expr, field, ih, lifts,
      List.map_append, List.map_cons, List.map_nil, VExpr.lift, ConstantRenaming.liftN]

theorem minor (name : Lean.Name) (u : VLevel) (c : Constructor) (A m : VExpr) :
    ConstantRenaming.expr ρ (minorType name u c A m) =
      minorType (ρ name) u (constructor ρ c) (ConstantRenaming.expr ρ A)
        (ConstantRenaming.expr ρ m) := by
  simp only [minorType, minor_aux, constructor, ConstantRenaming.expr, List.map_nil]

theorem recursor_tail (name : Lean.Name) (u : VLevel) (cs : List Constructor) (A m : VExpr) :
    ConstantRenaming.expr ρ (recursorTail name u cs A m) =
      recursorTail (ρ name) u (cs.map (constructor ρ)) (ConstantRenaming.expr ρ A)
        (ConstantRenaming.expr ρ m) := by
  induction cs generalizing A m <;> simp only [recursorTail, List.map_nil, List.map_cons,
    ConstantRenaming.expr, carrier, minor, *, VExpr.lift, ConstantRenaming.liftN]

theorem recursor_header (name : Lean.Name) (cs : List Constructor) :
    ConstantRenaming.constant ρ (recursorHeader name cs) =
      recursorHeader (ρ name) (cs.map (constructor ρ)) := by
  simp only [ConstantRenaming.constant, recursorHeader, ConstantRenaming.expr, motive, recursor_tail]

theorem headers (name : Lean.Name) (cs : List Constructor)
    (hr : ρ (.str name "rec") = .str (ρ name) "rec") :
    (PolynomialAdmission.headers name cs).map
      (fun h => (ρ h.1, ConstantRenaming.constant ρ h.2)) =
      PolynomialAdmission.headers (ρ name) (cs.map (constructor ρ)) := by
  simp only [PolynomialAdmission.headers, PolynomialConstructors.headers, constructorHeaders,
    List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    constructor_header, recursor_header, hr, constructor]
  rfl

end VibeMath.Research.PolynomialRenaming
