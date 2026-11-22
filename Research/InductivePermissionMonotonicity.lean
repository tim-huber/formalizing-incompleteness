import Research.InductiveObligationTyping

/-! Ordinary source metadata and equation-index premises survive environment extension. -/

open Lean4Lean

namespace VibeMath.Research

theorem InductiveFieldCertificates.FieldSorts.mono {env env' : VEnv} {U : Nat}
    {Γ ds : List VExpr} {us : List VLevel} (h : InductiveFieldCertificates.FieldSorts env U Γ ds us)
    (he : env ≤ env') : InductiveFieldCertificates.FieldSorts env' U Γ ds us := by
  induction ds generalizing Γ us with
  | nil => cases us <;> trivial
  | cons A ds ih =>
    cases us with
    | nil => contradiction
    | cons u us => exact ⟨h.1.mono he, ih h.2⟩

theorem InductiveFieldCertificates.SourceShape.mono {env env' : VEnv} {U : Nat} {Γ : List VExpr}
    {body : VExpr} {shape : InductiveElimination.Shape}
    (h : InductiveFieldCertificates.SourceShape env U Γ body shape) (he : env ≤ env') :
    InductiveFieldCertificates.SourceShape env' U Γ body shape := by
  obtain ⟨ds, target, hb, hs, ha⟩ := h
  exact ⟨ds, target, hb, hs.mono he, ha⟩

theorem InductivePermissions.Validated.mono {env env' : VEnv} {U : Nat}
    {b : InductiveSourceParser.Block} {m : InductivePermissions.Metadata}
    (h : InductivePermissions.Validated env U b m) (he : env ≤ env') :
    InductivePermissions.Validated env' U b m := by
  obtain ⟨first, hf, hu, hs, hb, hl, hk⟩ := h
  refine ⟨first, hf, hu, ?_, hb, hl, hk⟩
  exact hs.imp (fun _ _ h => h.mono he)

theorem InductiveGeneratedCertificates.EquationObligations.mono {env env' : VEnv} {U : Nat}
    {large : Bool} {b : InductiveSourceParser.Block} {types : List VExpr}
    (h : InductiveGeneratedCertificates.EquationObligations env U large b types) (he : env ≤ env') :
    InductiveGeneratedCertificates.EquationObligations env' U large b types := by
  intro c hc
  obtain ⟨rs, hr, ht⟩ := h c hc
  exact ⟨rs, hr, fun r hm => (ht r hm).mono he⟩

end VibeMath.Research
