import Research.ExtensionEnumeration
import Research.ArithmeticCertificateInstance

/-!
Arithmetic consequences of all completed safe extension histories have an exact
primitive-recursive certificate predicate. This removes the fixed-environment
restriction from enumeration. The downstream ExtensionBridge module establishes
deduction closure by combining histories from a suitably prepared interface.
-/

open Lean4Lean FFL FFL.FirstOrder

namespace VibeMath.Research.ExtensionArithmetic

open FiniteCertificates

/-- A closed core proof in some completed safe extension of the starting environment. -/
def Provable (initial : VEnv) (p : VExpr) : Prop :=
  ∃ ds env', SafeAdmission.History initial ds env' ∧ LeanTarget.Provable env' p

/-- The target proof system whose proofs may occur in any supported safe extension of the initial
environment. -/
def system (initial : VEnv) : ProofSystem where
  Sentence := VExpr
  Proves := Provable initial
  falsum := LeanSyntax.falseExpr
  neg := LeanSyntax.notExpr

/-- A candidate proof expression paired with the history and trace certificate witnessing its
derivation in a safe extension. -/
abbrev Certificate := VExpr × ExtensionEnumeration.Certificate

/-- Verify a proof term's translated arithmetic judgment using its declaration history and final
derivation trace. -/
def check (initial : List VObject) (φ : ArithmeticSentence) (c : Certificate) : Bool :=
  ExtensionEnumeration.check initial (ArithmeticCertificateInstance.proofJudgment φ c.1) c.2

theorem correct (initial : List VObject) (φ : ArithmeticSentence) :
    (∃ c, check initial φ c = true) ↔ Provable (environment initial) (LeanSyntax.formula φ) := by
  constructor
  · rintro ⟨⟨proof, c⟩, hc⟩
    obtain ⟨ds, env', hh, hp⟩ := (ExtensionEnumeration.correct initial
      (ArithmeticCertificateInstance.proofJudgment φ proof)).mp ⟨c, hc⟩
    exact ⟨ds, env', hh, proof, hp⟩
  · rintro ⟨ds, env', hh, proof, hp⟩
    obtain ⟨c, hc⟩ := (ExtensionEnumeration.correct initial
      (ArithmeticCertificateInstance.proofJudgment φ proof)).mpr ⟨ds, env', hh, hp⟩
    exact ⟨(proof, c), hc⟩

theorem check_primrec (initial : List VObject) : Primrec₂ (check initial) :=
  ExtensionEnumeration.check_primrec.comp
    (((Primrec.const initial).pair (ArithmeticCertificateInstance.proofJudgment_primrec.comp
      Primrec.fst (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd))

/-- Decode a numerical extension certificate, rejecting malformed codes before checking its history
and proof trace. -/
def checkCode (initial : List VObject) (φ : ArithmeticSentence) (code : Nat) : Bool :=
  match Encodable.decode₂ Certificate code with
  | none => false
  | some c => check initial φ c

theorem checkCode_primrec (initial : List VObject) : Primrec₂ (checkCode initial) := by
  have hs : Primrec₂ (fun (p : ArithmeticSentence × Nat) (c : Certificate) => check initial p.1 c) :=
    (check_primrec initial).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h := Primrec.option_casesOn (Primrec.decode₂.comp Primrec.snd) (Primrec.const false) hs
  apply h.of_eq
  intro p
  unfold checkCode
  cases Encodable.decode₂ Certificate p.2 <;> rfl

theorem code_correct (initial : List VObject) (φ : ArithmeticSentence) :
    (∃ code, checkCode initial φ code = true) ↔
      Provable (environment initial) (LeanSyntax.formula φ) := by
  rw [← correct]
  constructor
  · rintro ⟨code, hc⟩
    unfold checkCode at hc
    cases hd : Encodable.decode₂ Certificate code with
    | none => simp [hd] at hc
    | some c => exact ⟨c, by simpa [hd] using hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨Encodable.encode c, by simpa [checkCode, Encodable.decode₂_encode] using hc⟩

/-- The generic computable-certificate interface for arithmetic proofs in supported safe extensions
of the initial finite environment. -/
def certificates (initial : List VObject) :
    ArithmeticCertificates (system (environment initial)) LeanSyntax.formula where
  accepts p := checkCode initial p.1 p.2 = true
  computable := (Primrec.eq.comp (checkCode_primrec initial) (Primrec.const true)).computablePred
  correct := code_correct initial

theorem arithmeticTheory_re (initial : List VObject) :
    (arithmeticConsequences (system (environment initial)) LeanSyntax.formula).RE :=
  (certificates initial).theory_re

end VibeMath.Research.ExtensionArithmetic
