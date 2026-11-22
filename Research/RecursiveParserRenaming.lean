import Research.DependentRenaming
import Research.RecursiveFieldSelection

/-! Renaming preserves normalized positivity, application-spine extraction,
and exact family/parameter matching for recursive fields.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveRenaming

open ConstantRenaming RecursiveFieldParser RecursiveFieldSelection

/-- Rename every expression in a recursive argument telescope and its final indices. -/
def argument (ρ : Lean.Name → Lean.Name) (a : RecursiveArguments.Argument) : RecursiveArguments.Argument :=
  ⟨a.domains.map (expr ρ), a.indices.map (expr ρ)⟩

/-- Rename the constant head and ordinary arguments of an extracted application. -/
def spine (ρ : Lean.Name → Lean.Name) (s : Spine) : Spine :=
  ⟨ρ s.name, s.levels, s.arguments.map (expr ρ)⟩

/-- Rename every function domain and the final constant-headed application of a field. -/
def view (ρ : Lean.Name → Lean.Name) (v : View) : View :=
  ⟨v.domains.map (expr ρ), spine ρ v.target⟩

/-- Rename a parser family interface, preserving its universes and index count. -/
def family (ρ : Lean.Name → Lean.Name) (f : Family) : Family :=
  ⟨ρ f.name, f.levels, f.parameters.map (expr ρ), f.numIndices⟩

/-- Rename both the selected declared family and its extracted recursive argument. -/
def selected (ρ : Lean.Name → Lean.Name) (s : Selected) : Selected :=
  ⟨family ρ s.family, argument ρ s.argument⟩

variable (ρ : Equiv.Perm Lean.Name)

theorem expr_inverse (e : VExpr) : expr ρ.symm (expr ρ e) = e := by
  induction e <;> simp only [expr, Equiv.symm_apply_apply, *]

theorem expr_injective : Function.Injective (expr ρ) :=
  Function.LeftInverse.injective (expr_inverse ρ)

theorem exprs_injective : Function.Injective (List.map (expr ρ)) :=
  List.map_injective_iff.mpr (expr_injective ρ)

theorem contains (ns : List Lean.Name) (n : Lean.Name) : (ns.map ρ).contains (ρ n) = ns.contains n := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem free (ns : List Lean.Name) (e : VExpr) :
    StrictPositivity.free (ns.map ρ) (expr ρ e) = StrictPositivity.free ns e := by
  induction e <;> simp only [expr, StrictPositivity.free, contains, *]

theorem familyCheck (ns : List Lean.Name) (e : VExpr) :
    StrictPositivity.familyCheck (ns.map ρ) (expr ρ e) = StrictPositivity.familyCheck ns e := by
  induction e <;> simp only [expr, StrictPositivity.familyCheck, contains, free, *]

theorem positivity (ns : List Lean.Name) (e : VExpr) :
    StrictPositivity.check (ns.map ρ) (expr ρ e) = StrictPositivity.check ns e := by
  induction e <;> simp only [expr, StrictPositivity.check, free, familyCheck,
    StrictPositivity.free, StrictPositivity.familyCheck, contains, *]

theorem parse_spine (e : VExpr) :
    RecursiveFieldParser.spine (expr ρ e) = (RecursiveFieldParser.spine e).map (spine ρ) := by
  induction e with
  | app f a ih _ =>
    simp only [expr, RecursiveFieldParser.spine, ih, Option.map_map]
    congr 1
    funext s
    simp only [Function.comp_def, spine, List.map_append, List.map_cons, List.map_nil]
  | bvar | sort | const | lam | forallE => rfl

theorem parse_view (e : VExpr) :
    RecursiveFieldParser.view (expr ρ e) = (RecursiveFieldParser.view e).map (view ρ) := by
  induction e with
  | forallE A B _ ih =>
    simp only [expr, RecursiveFieldParser.view, ih, Option.map_map]
    congr 1
  | app f a _ _ =>
    change (RecursiveFieldParser.spine (expr ρ (.app f a))).map (fun s => (⟨[], s⟩ : View)) = _
    rw [parse_spine]
    simp only [RecursiveFieldParser.view, Option.map_map, Function.comp_def, view, List.map_nil]
  | bvar | sort | const | lam => rfl

theorem matches_family (f : Family) (v : View) :
    matchesFamily (family ρ f) (view ρ v) = matchesFamily f v := by
  unfold matchesFamily
  simp only [family, view, spine, List.length_map, ← List.map_take, List.map_map, Function.comp_def]
  have he : (v.target.arguments.take f.parameters.length).map (expr ρ) =
      (f.parameters.map (expr ρ)).map (fun p => p.liftN v.domains.length) ↔
      v.target.arguments.take f.parameters.length = f.parameters.map (fun p => p.liftN v.domains.length) := by
    rw [show (f.parameters.map (expr ρ)).map (fun p => p.liftN v.domains.length) =
      (f.parameters.map (fun p => p.liftN v.domains.length)).map (expr ρ) by
        simp only [List.map_map, Function.comp_def, ConstantRenaming.liftN]]
    exact (exprs_injective ρ).eq_iff
  have he' := he
  simp only [List.map_map, Function.comp_def] at he'
  simp only [he', Equiv.apply_eq_iff_eq]

theorem extract_argument (f : Family) (v : View) :
    RecursiveFieldParser.argument (family ρ f) (view ρ v) = argument ρ (RecursiveFieldParser.argument f v) := by
  simp only [RecursiveFieldParser.argument, family, view, spine, argument, List.length_map, List.map_drop]

theorem select (fs : List Family) (v : View) :
    RecursiveFieldSelection.select (fs.map (family ρ)) (view ρ v) =
      (RecursiveFieldSelection.select fs v).map (selected ρ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, RecursiveFieldSelection.select, matches_family]
    split <;> simp only [ih, Option.map_some, extract_argument, selected]

theorem classify (ns : List Lean.Name) (fs : List Family) (e : VExpr) :
    RecursiveFieldSelection.classify (ns.map ρ) (fs.map (family ρ)) (expr ρ e) =
      (RecursiveFieldSelection.classify ns fs e).map (Option.map (selected ρ)) := by
  unfold RecursiveFieldSelection.classify
  rw [free, positivity]
  split_ifs
  · rfl
  · rw [parse_view]
    cases RecursiveFieldParser.view e with
    | none => rfl
    | some v => simp only [Option.map_some, Option.bind_some, select, Option.map_map]; rfl
  · rfl

end VibeMath.Research.RecursiveRenaming
