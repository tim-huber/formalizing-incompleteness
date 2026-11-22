import Research.TelescopeParsing
import Research.InductiveElimination
import Research.TraceComputability

/-! Certify elimination metadata against the actual constructor field domains.
Every claimed field universe requires a checked core typing trace in its exact
dependent context. Output arguments are extracted from the original constructor
body, so the elimination test cannot use unrelated supplied metadata.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveFieldCertificates

open DependentTelescope CoreSteps FiniteCertificates RecursiveFieldParser

/-- The field's sort and a numerical certificate of its typing judgment. -/
abbrev Certificate := VLevel × Nat

/-- Exact typing of every dependent field domain at the claimed sort. -/
def FieldSorts (env : VEnv) (U : Nat) : List VExpr → List VExpr → List VLevel → Prop
  | _, [], [] => True
  | Γ, A :: ds, u :: us => env.HasType U Γ A (.sort u) ∧ FieldSorts env U (A :: Γ) ds us
  | _, _, _ => False

/-- Check one trace per actual source field, extending the context by that field. -/
def checkFields (objects : List VObject) (U : Nat) :
    List VExpr → List VExpr → List Certificate → Bool
  | _, [], cs => decide (cs = [])
  | Γ, A :: ds, c :: cs =>
    TraceCertificates.checkCode objects ⟨U, Γ, A, A, .sort c.1⟩ c.2 &&
      checkFields objects U (A :: Γ) ds cs
  | _, _ :: _, [] => false

theorem FieldSorts.length {env : VEnv} {U : Nat} {Γ ds : List VExpr} {us : List VLevel}
    (h : FieldSorts env U Γ ds us) : us.length = ds.length := by
  induction ds generalizing Γ us with
  | nil => cases us <;> first | rfl | contradiction
  | cons A ds ih =>
    cases us with
    | nil => contradiction
    | cons u us => exact congrArg Nat.succ (ih h.2)

theorem FieldSorts.wellFormed {env : VEnv} {U : Nat} {Γ ds : List VExpr} {us : List VLevel}
    (h : FieldSorts env U Γ ds us) : WellFormed env U Γ ds := by
  induction ds generalizing Γ us with
  | nil => trivial
  | cons A ds ih =>
    cases us with
    | nil => contradiction
    | cons u us => exact ⟨⟨u, h.1⟩, ih h.2⟩

/-- Accepted traces certify the precise field sorts consumed by the elimination test. -/
theorem checkFields_sound {objects : List VObject} {U : Nat} {Γ ds : List VExpr}
    {cs : List Certificate} (h : checkFields objects U Γ ds cs = true) :
    FieldSorts (environment objects) U Γ ds (cs.map Prod.fst) := by
  induction ds generalizing Γ cs with
  | nil =>
    have he : cs = [] := by simpa [checkFields] using h
    subst cs
    trivial
  | cons A ds ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨(TraceCertificates.numerical_certificate_iff objects _).mp ⟨c.2, hc⟩, ih hr⟩

/-- Any true field-sort judgments have finite certificates; no oracle is required. -/
theorem checkFields_complete {objects : List VObject} {U : Nat} {Γ ds : List VExpr}
    {us : List VLevel} (h : FieldSorts (environment objects) U Γ ds us) :
    ∃ cs : List Certificate, cs.map Prod.fst = us ∧ checkFields objects U Γ ds cs = true := by
  induction ds generalizing Γ us with
  | nil => cases us <;> first | exact ⟨[], rfl, rfl⟩ | contradiction
  | cons A ds ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      obtain ⟨code, hc⟩ := (TraceCertificates.numerical_certificate_iff objects
        (⟨U, Γ, A, A, .sort u⟩ : Judgment)).mpr h.1
      obtain ⟨cs, he, hr⟩ := ih h.2
      exact ⟨(u, code) :: cs, by simp [he], by simp [checkFields, hc, hr]⟩

/-- Extract actual output arguments and verify every claimed field sort. -/
def metadata (objects : List VObject) (U : Nat) (Γ : List VExpr) (body : VExpr)
    (cs : List Certificate) : Option InductiveElimination.Shape := do
  let parsed := TelescopeParsing.telescope body
  let target ← spine parsed.2
  if checkFields objects U Γ parsed.1 cs then some (cs.map Prod.fst, target.arguments) else none

/-- A shape comes from the entire source body and its correctly typed field telescope. -/
def SourceShape (env : VEnv) (U : Nat) (Γ : List VExpr) (body : VExpr)
    (shape : InductiveElimination.Shape) : Prop :=
  ∃ ds : List VExpr, ∃ target : Spine,
    body = foralls ds target.expr ∧ FieldSorts env U Γ ds shape.1 ∧
      target.arguments = shape.2

theorem spine_apply {f : VExpr} {s : Spine} (h : spine f = some s) (args : List VExpr) :
    spine (DependentArguments.apply f args) = some { s with arguments := s.arguments ++ args } := by
  induction args generalizing f s with
  | nil => simpa [DependentArguments.apply] using h
  | cons a args ih =>
    have hs : spine (.app f a) = some { s with arguments := s.arguments ++ [a] } := by
      simp [spine, h]
    simpa [DependentArguments.apply, List.append_assoc] using ih hs

theorem spine_expr (s : Spine) : spine s.expr = some s := by
  simpa [Spine.expr] using spine_apply (s := ⟨s.name, s.levels, []⟩) rfl s.arguments

theorem telescope_of_spine {e : VExpr} {s : Spine} (h : spine e = some s) :
    TelescopeParsing.telescope e = ([], e) := by
  cases e <;> first | rfl | cases h

/-- Metadata accepted for elimination is tied to the exact original constructor expression. -/
theorem metadata_sound {objects : List VObject} {U : Nat} {Γ : List VExpr} {body : VExpr}
    {cs : List Certificate} {shape : InductiveElimination.Shape}
    (h : metadata objects U Γ body cs = some shape) :
    SourceShape (environment objects) U Γ body shape := by
  obtain ⟨target, ht, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  · cases h
    refine ⟨(TelescopeParsing.telescope body).1, target, ?_, checkFields_sound hc, rfl⟩
    rw [spine_sound ht, TelescopeParsing.telescope_sound]

/-- Every source shape with true field-sort judgments can supply accepted finite metadata. -/
theorem metadata_complete {objects : List VObject} {U : Nat} {Γ : List VExpr} {body : VExpr}
    {shape : InductiveElimination.Shape} (h : SourceShape (environment objects) U Γ body shape) :
    ∃ cs : List Certificate, metadata objects U Γ body cs = some shape := by
  obtain ⟨ds, target, rfl, hf, ht⟩ := h
  obtain ⟨cs, hs, hc⟩ := checkFields_complete hf
  refine ⟨cs, ?_⟩
  simp [metadata, TelescopeParsing.telescope_foralls, telescope_of_spine (spine_expr target),
    spine_expr, hc, hs, ht]

theorem metadata_iff (objects : List VObject) (U : Nat) (Γ : List VExpr) (body : VExpr)
    (shape : InductiveElimination.Shape) :
    (∃ cs, metadata objects U Γ body cs = some shape) ↔ SourceShape (environment objects) U Γ body shape :=
  ⟨fun ⟨_, h⟩ => metadata_sound h, metadata_complete⟩

/-- Field-universe checking uses every certified field sort, including the Prop exception. -/
def bounds (result : VLevel) (shape : InductiveElimination.Shape) : Bool :=
  shape.1.all (fun u => InductiveUniverses.fieldAllowed u result)

theorem bounds_iff (result : VLevel) (shape : InductiveElimination.Shape) :
    bounds result shape = true ↔ ∀ u ∈ shape.1, result ≈ .zero ∨ u ≤ result := by
  simp [bounds, InductiveUniverses.fieldAllowed_iff]

end VibeMath.Research.InductiveFieldCertificates
