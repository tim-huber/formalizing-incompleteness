import Research.GeneratedPackageFinite
import Research.FiniteSideConditions
import Research.ComputabilityRules

/-! Primitive-recursive insertion of finite generated packages. These algorithms
only update data; admission still requires an independently proved schema. -/

open Lean4Lean

namespace VibeMath.Research.GeneratedPackage

open FiniteAdmission FiniteCertificates RecordCoding

/-- Lossless encoding of a generated package by its two finite lists. -/
def packageEquivalence : Package ≃
    List (Lean.Name × VConstant) × List VDefEq where
  toFun p := (p.headers, p.equations)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodablePackage : Primcodable Package :=
  Primcodable.ofEquiv _ packageEquivalence

theorem headers_primrec : Primrec Package.headers := Primrec.fst.comp Primrec.of_equiv
theorem equations_primrec : Primrec Package.equations := Primrec.snd.comp Primrec.of_equiv

/-- Freshness checking and single-header insertion are primitive recursive. -/
theorem addConstant_primrec : Primrec (fun p : List VObject × Lean.Name × VConstant =>
    addConstant p.1 p.2.1 p.2.2) := by
  have hfresh : Primrec (fun p : List VObject × Lean.Name × VConstant =>
      some (VObject.const p.2.1 p.2.2 :: p.1)) := by primrec
  have h := Primrec.option_casesOn
    (FiniteSideConditions.lookupConstant_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    hfresh (Primrec₂.const none (β := VConstant))
  apply h.of_eq
  intro p
  unfold addConstant
  cases lookupConstant p.1 p.2.1 <;> rfl

private theorem foldl_none (headers : List (Lean.Name × VConstant)) :
    headers.foldl (fun state entry => state.bind
      (fun os => addConstant os entry.1 entry.2)) none = none := by
  induction headers <;> simp [*]

/-- Sequential insertion is a finite fold, with failure propagated unchanged. -/
theorem addHeadersFinite_eq_foldl (objects : List VObject)
    (headers : List (Lean.Name × VConstant)) :
    addHeadersFinite objects headers = headers.foldl (fun state entry =>
      state.bind (fun os => addConstant os entry.1 entry.2)) (some objects) := by
  induction headers generalizing objects with
  | nil => rfl
  | cons entry rest ih =>
    simp only [addHeadersFinite, List.foldl_cons]
    cases h : addConstant objects entry.1 entry.2 with
    | none => simp [h, foldl_none]
    | some next => simpa [h] using ih next

theorem addHeadersFinite_primrec : Primrec₂ addHeadersFinite := by
  have hstep : Primrec₂ (fun (_ : List VObject × List (Lean.Name × VConstant))
      (s : Option (List VObject) × (Lean.Name × VConstant)) =>
      s.1.bind (fun os => addConstant os s.2.1 s.2.2)) := by
    apply Primrec.option_bind (Primrec.fst.comp Primrec.snd)
    exact addConstant_primrec.comp (Primrec.snd.pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact (Primrec.list_foldl Primrec.snd (Primrec.option_some.comp Primrec.fst) hstep).of_eq
    (fun p => (addHeadersFinite_eq_foldl p.1 p.2).symm)

theorem addEquationsFinite_eq_foldl (objects : List VObject) (equations : List VDefEq) :
    addEquationsFinite objects equations =
      equations.foldl (fun os eq => .defeq eq :: os) objects := by
  induction equations generalizing objects with
  | nil => rfl
  | cons eq rest ih => exact ih (.defeq eq :: objects)

theorem addEquationsFinite_primrec : Primrec₂ addEquationsFinite := by
  have hstep : Primrec₂ (fun (_ : List VObject × List VDefEq)
      (s : List VObject × VDefEq) => .defeq s.2 :: s.1) := by primrec
  exact (Primrec.list_foldl Primrec.snd Primrec.fst hstep).of_eq
    (fun p => (addEquationsFinite_eq_foldl p.1 p.2).symm)

/-- All freshness tests and generated insertions form one primitive-recursive update. -/
theorem addFinite_primrec : Primrec₂ addFinite := by
  unfold addFinite
  apply Primrec.option_map
    (addHeadersFinite_primrec.comp Primrec.fst (headers_primrec.comp Primrec.snd))
  exact addEquationsFinite_primrec.comp Primrec.snd
    (equations_primrec.comp (Primrec.snd.comp Primrec.fst))

end VibeMath.Research.GeneratedPackage
