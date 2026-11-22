import Research.PolynomialEquationComputability
import Research.PolynomialParserComputability

/-! Complete effective admission for arbitrary finite polynomial signatures. -/

namespace VibeMath.Research.PolynomialAdmission

open PolynomialCoding

/-- Generation, freshness checking, and finite installation are primitive recursive. -/
theorem addFinite_primrec : Primrec₂ addFinite :=
  GeneratedPackage.addFinite_primrec.comp Primrec.fst
    (PolynomialComputability.package_primrec.comp
      (schema_name_primrec.comp Primrec.snd) (schema_constructors_primrec.comp Primrec.snd))

/-- The complete parser and generated update form one primitive-recursive admission procedure. -/
theorem admit_primrec : Primrec₂ admit := by
  unfold admit
  apply Primrec.option_bind (PolynomialComputability.recognize_primrec.comp Primrec.snd)
  exact addFinite_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

end VibeMath.Research.PolynomialAdmission
