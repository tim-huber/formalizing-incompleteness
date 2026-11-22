import Research.CertificateMonotonicity
import Research.InductiveGeneratedCertificates

/-! Generated index certificates are reusable at the later recursor insertion stage. -/

open Lean4Lean

namespace VibeMath.Research

open FiniteCertificates MutualHeaders MutualEquations

theorem MutualIndexCertificates.headerCheck_mono {objects objects' : List VObject} {U : Nat}
    {Γ : List VExpr} {fs : List Indexed} {v : VLevel} {p : DependentMinors.Plan} {f : Indexed} {code : Nat}
    (h : MutualIndexCertificates.headerCheck objects U Γ fs v p f code = true)
    (he : environment objects ≤ environment objects') :
    MutualIndexCertificates.headerCheck objects' U Γ fs v p f code = true :=
  ArgumentRequestLists.check_mono h he

theorem MutualIndexCertificates.equationCheck_mono {objects objects' : List VObject} {U : Nat}
    {Γ : List VExpr} {es : List Entry} {v : VLevel} {types : List VExpr}
    {p : DependentMinors.Plan} {f : Indexed} {code : Nat}
    (h : MutualIndexCertificates.equationCheck objects U Γ es v types p f code = true)
    (he : environment objects ≤ environment objects') :
    MutualIndexCertificates.equationCheck objects' U Γ es v types p f code = true :=
  ArgumentRequestLists.check_mono h he

namespace InductiveGeneratedCertificates

theorem headerConstructor_mono {objects objects' : List VObject} {U : Nat} {Γ : List VExpr}
    {fs : List Indexed} {v : VLevel} {c : MutualHeaders.Constructor} {code : Nat}
    (h : headerConstructor objects U Γ fs v c code = true) (he : environment objects ≤ environment objects') :
    headerConstructor objects' U Γ fs v c code = true := by
  unfold headerConstructor at h ⊢
  cases hf : fs[c.familyIndex]? with
  | none => simp [hf] at h
  | some f =>
    cases hp : planFor fs c f with
    | none => simp [hf, hp] at h
    | some p =>
      simp only [hf, hp, Option.bind_some, Option.map_some, Option.getD_some] at h ⊢
      exact MutualIndexCertificates.headerCheck_mono h he

theorem headerChecks_mono {objects objects' : List VObject} {U : Nat} {large : Bool}
    {b : InductiveSourceParser.Block} {code : Nat}
    (h : headerChecks objects U large b code = true) (he : environment objects ≤ environment objects') :
    headerChecks objects' U large b code = true := by
  obtain ⟨hn, hc⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨hn,
    List.all_eq_true.mpr (fun c hm => headerConstructor_mono (List.all_eq_true.mp hc c hm) he)⟩

theorem equationConstructor_mono {objects objects' : List VObject} {U : Nat} {Γ : List VExpr}
    {es : List Entry} {v : VLevel} {types : List VExpr} {c : MutualHeaders.Constructor} {code : Nat}
    (h : equationConstructor objects U Γ es v types c code = true) (he : environment objects ≤ environment objects') :
    equationConstructor objects' U Γ es v types c code = true := by
  unfold equationConstructor at h ⊢
  dsimp only at h ⊢
  generalize hfs : families es = fs at h ⊢
  cases hf : fs[c.familyIndex]? with
  | none => simp [hf] at h
  | some f =>
    cases hp : plan es v types c f with
    | none => simp [hf, hp] at h
    | some p =>
      simp only [hf, hp, Option.bind_some, Option.map_some, Option.getD_some] at h ⊢
      exact MutualIndexCertificates.equationCheck_mono h he

theorem equationChecks_mono {objects objects' : List VObject} {U : Nat} {large : Bool}
    {b : InductiveSourceParser.Block} {types : List VExpr} {code : Nat}
    (h : equationChecks objects U large b types code = true) (he : environment objects ≤ environment objects') :
    equationChecks objects' U large b types code = true :=
  List.all_eq_true.mpr (fun c hm => equationConstructor_mono (List.all_eq_true.mp h c hm) he)

end InductiveGeneratedCertificates

end VibeMath.Research
