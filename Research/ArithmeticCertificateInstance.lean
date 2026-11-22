import Research.TranslationComputability
import Research.TraceComputability
import Research.LeanTarget

/-!
The certificate obligation is discharged for every finite core environment.
No soundness, consistency, or safe-admission claim about that environment is
assumed or concluded by constructing these certificates.
-/

open Lean4Lean FFL FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

namespace VibeMath.Research.ArithmeticCertificateInstance

open CoreSteps

/-- The closed core typing judgment that `proof` proves the translation of the arithmetic sentence
`φ`. -/
def proofJudgment (φ : ArithmeticSentence) (proof : VExpr) : Judgment :=
  ⟨0, [], proof, proof, LeanSyntax.formula φ⟩

theorem proofJudgment_primrec : Primrec₂ proofJudgment :=
  RecordCoding.judgment_mk_primrec.comp
    ((Primrec.const 0).pair ((Primrec.const []).pair
      (Primrec.snd.pair (Primrec.snd.pair (TranslationComputability.formula_primrec.comp Primrec.fst)))))

/-- Unpair the code into an encoded proof expression and an encoded trace, then verify that trace
against the translated sentence. -/
def check (objects : List VObject) (φ : ArithmeticSentence) (code : Nat) : Bool :=
  match Encodable.decode₂ VExpr code.unpair.1 with
  | none => false
  | some proof => TraceCertificates.checkCode objects (proofJudgment φ proof) code.unpair.2

theorem check_primrec (objects : List VObject) : Primrec₂ (check objects) := by
  have hs : Primrec₂ (fun (p : ArithmeticSentence × Nat) (proof : VExpr) =>
      TraceCertificates.checkCode objects (proofJudgment p.1 proof) p.2.unpair.2) :=
    TraceCertificates.checkCode_primrec.comp
      ((Primrec.const objects).pair
        ((proofJudgment_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))))
  have h := Primrec.option_casesOn
    (Primrec.decode₂.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.const false) hs
  apply h.of_eq
  rintro ⟨φ, n⟩
  unfold check
  cases Encodable.decode₂ VExpr n.unpair.1 <;> rfl

theorem correct (objects : List VObject) (φ : ArithmeticSentence) :
    (∃ code : Nat, check objects φ code = true) ↔
      LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.formula φ) := by
  constructor
  · rintro ⟨code, hc⟩
    unfold check at hc
    cases hd : Encodable.decode₂ VExpr code.unpair.1 with
    | none => simp [hd] at hc
    | some proof =>
      rw [hd] at hc
      have hp := (TraceCertificates.numerical_certificate_iff objects (proofJudgment φ proof)).mp
        ⟨code.unpair.2, hc⟩
      exact ⟨proof, hp⟩
  · rintro ⟨proof, hp⟩
    obtain ⟨code, hc⟩ := (TraceCertificates.numerical_certificate_iff objects (proofJudgment φ proof)).mpr hp
    refine ⟨Nat.pair (Encodable.encode proof) code, ?_⟩
    simpa only [check, Nat.unpair_pair, Encodable.decode₂_encode] using hc

/-- Instantiate the generic certificate interface with the proved computable checker and its
soundness/completeness equivalence. -/
def certificates (objects : List VObject) :
    ArithmeticCertificates (LeanTarget.system (FiniteCertificates.environment objects)) LeanSyntax.formula where
  accepts p := check objects p.1 p.2 = true
  computable := (Primrec.eq.comp (check_primrec objects) (Primrec.const true)).computablePred
  correct := correct objects

theorem arithmeticTheory_re (objects : List VObject) :
    (LeanTarget.arithmeticTheory (FiniteCertificates.environment objects)).RE :=
  (certificates objects).theory_re

/-- In the finite-environment specialization, effective enumeration is now a
theorem. Only logical lookup/ordering facts, arithmetic strength, and the stated
consistency premise are needed here. This does not assert that the chosen
finite environment is standard Lean. -/
theorem independent_arithmetic (objects : List VObject)
    (signature : LeanTyping.Signature (FiniteCertificates.environment objects))
    (ordered : (FiniteCertificates.environment objects).Ordered)
    (logic : PropositionalRules.Signature (FiniteCertificates.environment objects))
    (existsIntro : (FiniteCertificates.environment objects).constants ``Exists.intro =
      some ⟨1, ExistentialRules.existsIntroType⟩)
    (existsElim : (FiniteCertificates.environment objects).constants ``Exists.elim =
      some ⟨1, ExistentialRules.existsElimType⟩)
    (arithmetic : ∀ φ ∈ 𝗜𝚺₁,
      LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.formula φ))
    (consistent : ¬ LeanTarget.Provable (FiniteCertificates.environment objects) LeanSyntax.falseExpr) :
    ∃ φ : ArithmeticSentence,
      (FiniteCertificates.environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) ∧
      ¬ LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.formula φ) ∧
      ¬ LeanTarget.Provable (FiniteCertificates.environment objects) (LeanSyntax.notExpr (LeanSyntax.formula φ)) :=
  LeanTarget.independent_arithmetic_of_obligations
    { signature, ordered, logic, existsIntro, existsElim, arithmetic,
      certificates := certificates objects } consistent

end VibeMath.Research.ArithmeticCertificateInstance
