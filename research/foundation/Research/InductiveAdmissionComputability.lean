import Research.InductiveAdmissionChecker
import Research.WrapperComputability
import Research.UnaryInductiveComputability

/-! Effective classification and dispatch for the closed inductive schema catalog. -/

open Lean4Lean

namespace VibeMath.Research.InductiveAdmissionChecker

theorem recognize_primrec : Primrec recognize := by
  have hnone : Primrec (fun d => (UnaryInductiveAdmission.recognize d).map
      (Sum.inr : UnaryInductiveAdmission.Names → Schema)) :=
    Primrec.option_map UnaryInductiveAdmission.recognize_primrec
      (Primrec.sumInr.comp Primrec.snd)
  have hsome : Primrec₂ (fun (_ : VInductDecl) (n : WrapperAdmission.Names) =>
      some (Sum.inl n : Schema)) :=
    Primrec.option_some.comp (Primrec.sumInl.comp Primrec.snd)
  have h := Primrec.option_casesOn WrapperAdmission.recognize_primrec hnone hsome
  apply h.of_eq
  intro d
  unfold recognize
  cases WrapperAdmission.recognize d <;> rfl

/-- Effective dispatch does not add any unproved declaration rule. -/
theorem addFinite_primrec
    (wrapper : Primrec₂ WrapperAdmission.addFinite) : Primrec₂ addFinite := by
  apply (RecordCoding.sum_cases_primrec wrapper UnaryInductiveAdmission.addFinite_primrec).of_eq
  intro objects s
  cases s <;> rfl

theorem admit_primrec (wrapper : Primrec₂ WrapperAdmission.addFinite) : Primrec₂ admit := by
  unfold admit
  apply Primrec.option_bind (recognize_primrec.comp Primrec.snd)
  exact (addFinite_primrec wrapper).comp (Primrec.fst.comp Primrec.fst) Primrec.snd

end VibeMath.Research.InductiveAdmissionChecker
