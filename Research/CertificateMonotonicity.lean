import Research.ArgumentRequestLists

/-! Numerical certificates survive extensions that preserve constants and equations.
The same code is retained; no proof search or new certificate is required.
-/

open Lean4Lean

namespace VibeMath.Research

open CoreSteps CoreCertificates FiniteCertificates

theorem CoreSteps.Rule.Conditions.mono {env env' : VEnv} {U : Nat} {Γ : List VExpr} {r : Rule}
    (h : r.Conditions env U Γ) (he : env ≤ env') : r.Conditions env' U Γ := by
  cases r with
  | constant name ci us vs => exact ⟨he.constants h.1, h.2⟩
  | equation eqn us => exact ⟨he.defeqs h.1, h.2⟩
  | _ => exact h

theorem TraceCertificates.Valid.mono {env env' : VEnv} {ss : List Step}
    (h : TraceCertificates.Valid env ss) (he : env ≤ env') : TraceCertificates.Valid env' ss := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h.1.mono he, h.2.1, ih h.2.2⟩

theorem TraceCertificates.checkCode_mono {objects objects' : List VObject} {j : Judgment} {code : Nat}
    (h : TraceCertificates.checkCode objects j code = true) (he : environment objects ≤ environment objects') :
    TraceCertificates.checkCode objects' j code = true := by
  obtain ⟨ss, hd, hv, hj⟩ := (TraceCertificates.checkCode_iff ..).mp h
  exact (TraceCertificates.checkCode_iff ..).mpr ⟨ss, hd, hv.mono he, hj⟩

theorem JudgmentCertificates.check_mono {objects objects' : List VObject} {js : List Judgment} {code : Nat}
    (h : JudgmentCertificates.check objects js code = true) (he : environment objects ≤ environment objects') :
    JudgmentCertificates.check objects' js code = true :=
  List.all_eq_true.mpr (fun j hj => TraceCertificates.checkCode_mono (List.all_eq_true.mp h j hj) he)

theorem ArgumentRequestLists.check_mono {objects objects' : List VObject}
    {rs : List ArgumentRequestLists.Request} {code : Nat}
    (h : ArgumentRequestLists.check objects rs code = true) (he : environment objects ≤ environment objects') :
    ArgumentRequestLists.check objects' rs code = true := by
  unfold ArgumentRequestLists.check at h ⊢
  cases hg : ArgumentRequestLists.generate rs with
  | none => simp [hg] at h
  | some js =>
    simp only [hg] at h ⊢
    exact JudgmentCertificates.check_mono h he

end VibeMath.Research
