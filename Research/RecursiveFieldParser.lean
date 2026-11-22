import Research.StrictPositivity
import Research.CoreSteps

/-! Extract recursive-field structure from normalized constructor syntax.
The parser retains every dependent function domain and every family argument.
Its coverage theorem applies to all strictly positive fields in the normalized
grammar, rather than a selected list of inductive signatures. Shared-parameter
matching and index arity are checked separately against an actual family header.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveFieldParser

open DependentTelescope DependentArguments StrictPositivity

/-- The constant head and all arguments of an application spine. -/
structure Spine where
  /-- Fully qualified constant name. -/
  name : Lean.Name
  /-- Its universe arguments. -/
  levels : List VLevel
  /-- Ordinary arguments in application order. -/
  arguments : List VExpr

/-- Reconstruct the complete application, without dropping parameters or indices. -/
def Spine.expr (s : Spine) : VExpr := apply (.const s.name s.levels) s.arguments

/-- Read a constant-headed application spine. -/
def spine : VExpr → Option Spine
  | .const n us => some ⟨n, us, []⟩
  | .app f a => (spine f).map fun s => { s with arguments := s.arguments ++ [a] }
  | _ => none

theorem apply_append (f : VExpr) (xs ys : List VExpr) :
    apply f (xs ++ ys) = apply (apply f xs) ys := by
  induction xs generalizing f <;> simp [DependentArguments.apply, *]

/-- Parsing the head and its arguments preserves the complete source expression. -/
theorem spine_sound {e : VExpr} {s : Spine} (h : spine e = some s) : s.expr = e := by
  induction e generalizing s with
  | const n us => cases h; rfl
  | app f a ih _ =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Spine.expr, apply_append, DependentArguments.apply] using congrArg (VExpr.app · a) (ih ht)
  | bvar | sort | lam | forallE => cases h

/-- A family-application derivation identifies the head and checks all its arguments. -/
theorem family_spine {families : List Lean.Name} {e : VExpr}
    (h : FamilyApplication families e) :
    ∃ s, spine e = some s ∧ s.name ∈ families ∧
      ∀ a ∈ s.arguments, free families a = true := by
  induction h with
  | head hn => exact ⟨⟨_, _, []⟩, rfl, hn, by simp⟩
  | @app f a _ ha ih =>
    obtain ⟨s, hs, hn, hargs⟩ := ih
    refine ⟨{ s with arguments := s.arguments ++ [a] }, ?_, hn, ?_⟩
    · simp [spine, hs]
    · intro a hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hargs a hmem
      · simpa only [List.mem_singleton.mp hmem] using ha

/-- A function-valued recursive field before parameters and indices are separated. -/
structure View where
  /-- Dependent domains, in binding order. -/
  domains : List VExpr
  /-- The final constant-headed family application. -/
  target : Spine

/-- Reconstruct the field from every retained domain and argument. -/
def View.expr (v : View) : VExpr := foralls v.domains v.target.expr

/-- Extract function domains and the final constant-headed application. -/
def view : VExpr → Option View
  | .forallE A B => (view B).map fun v => { v with domains := A :: v.domains }
  | e => (spine e).map fun s => ⟨[], s⟩

theorem view_of_family {families : List Lean.Name} {e : VExpr}
    (h : FamilyApplication families e) : view e = (spine e).map (fun s => ⟨[], s⟩) := by
  cases h <;> rfl

/-- Extraction preserves the exact field, including dependencies between function inputs. -/
theorem view_sound {e : VExpr} {v : View} (h : view e = some v) : v.expr = e := by
  induction e generalizing v with
  | forallE A B _ ih =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (VExpr.forallE A) (ih hw)
  | bvar | sort | const | app | lam =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact spine_sound hs

/-- Occurrence conditions on the extracted syntax, without arity or universe claims. -/
def View.Positive (families : List Lean.Name) (v : View) : Prop :=
  v.target.name ∈ families ∧
  (∀ A ∈ v.domains, free families A = true) ∧
  (∀ a ∈ v.target.arguments, free families a = true)

/-- Every positive field containing a declared family has a complete extracted view. -/
theorem view_complete {families : List Lean.Name} {e : VExpr}
    (h : Positive families e) (hf : free families e = false) :
    ∃ v, view e = some v ∧ v.Positive families := by
  induction h with
  | independent h => simp [h] at hf
  | recursive h =>
    obtain ⟨s, hs, hn, ha⟩ := family_spine h
    exact ⟨⟨[], s⟩, by rw [view_of_family h, hs]; rfl, hn, by simp, ha⟩
  | @forallE A B hA _ ih =>
    have hB : free families B = false := by simpa [free, hA] using hf
    obtain ⟨v, hv, hn, hd, ha⟩ := ih hB
    refine ⟨{ v with domains := A :: v.domains }, ?_, hn, ?_, ha⟩
    · simp [view, hv]
    · intro A hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hA
      · exact hd A hmem

/-- A checked positive view reconstructs a positive field. -/
theorem View.Positive.sound {families : List Lean.Name} {v : View}
    (h : v.Positive families) : StrictPositivity.Positive families v.expr :=
  StrictPositivity.Positive.foralls v.domains h.2.1
    (.recursive ((FamilyApplication.head h.1).apply v.target.arguments h.2.2))

/-- All positive normalized fields are either independent or have an exact recursive view. -/
theorem coverage (families : List Lean.Name) (e : VExpr)
    (h : check families e = true) :
    free families e = true ∨ ∃ v, view e = some v ∧ v.expr = e ∧ v.Positive families := by
  cases hf : free families e with
  | true => exact Or.inl rfl
  | false =>
    obtain ⟨v, hv, hp⟩ := view_complete (check_sound families e h) hf
    exact Or.inr ⟨v, hv, view_sound hv, hp⟩

/-- A family signature at the field's surrounding context. -/
structure Family where
  /-- The selected family in the mutual block. -/
  name : Lean.Name
  /-- Exactly the universes of the declaration being generated. -/
  levels : List VLevel
  /-- Shared parameters before the recursive field's own function binders. -/
  parameters : List VExpr
  /-- Number of indices after those parameters. -/
  numIndices : Nat

/-- The family applied to the actual shared parameters. -/
def Family.expr (f : Family) : VExpr := apply (.const f.name f.levels) f.parameters

/-- Check the exact family, universes, shared parameters, and total index arity. -/
def matchesFamily (f : Family) (v : View) : Bool :=
  decide (v.target.name = f.name ∧ v.target.levels = f.levels ∧
    v.target.arguments.take f.parameters.length =
      f.parameters.map (fun p => p.liftN v.domains.length) ∧
    v.target.arguments.length = f.parameters.length + f.numIndices)

/-- Retain the dependent function domains and remove only the checked shared parameters. -/
def argument (f : Family) (v : View) : RecursiveArguments.Argument :=
  ⟨v.domains, v.target.arguments.drop f.parameters.length⟩

theorem apply_lift (f : VExpr) (xs : List VExpr) (n k : Nat) :
    (apply f xs).liftN n k = apply (f.liftN n k) (xs.map fun x => x.liftN n k) := by
  induction xs generalizing f <;> simp [DependentArguments.apply, VExpr.liftN, *]

/-- Accepted parameter matching reconstructs the exact recursive field type. -/
theorem matches_sound {f : Family} {v : View} (h : matchesFamily f v = true) :
    (argument f v).type f.expr = v.expr ∧ (argument f v).indices.length = f.numIndices := by
  obtain ⟨hn, hu, hp, hl⟩ := of_decide_eq_true h
  constructor
  · unfold RecursiveArguments.Argument.type RecursiveArguments.Argument.at argument
      Family.expr View.expr Spine.expr
    simp only [apply_lift, VExpr.liftN, ← apply_append, ← hp, List.take_append_drop, hn, hu]
  · simp only [argument, List.length_drop]
    omega

end VibeMath.Research.RecursiveFieldParser
