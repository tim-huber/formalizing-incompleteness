import Research.FiniteAdmission
import Research.DeclarationEquality
import Research.DeclarationCoding
import Research.TraceComputability

/-!
Exact numerical certificates for the completed safe declaration rules.
Both the declared type and the body are checked in the preceding environment.
-/

open Lean4Lean

namespace VibeMath.Research.AdmissionCertificates

open CoreSteps FiniteCertificates FiniteAdmission

instance (ci : VConstVal) : Decidable (DeclarationPolicy.AllowedAxiom ci) :=
  inferInstanceAs (Decidable (ci = DeclarationPolicy.propExtAxiom ∨
    ci = DeclarationPolicy.choiceAxiom ∨ ci = DeclarationPolicy.quotSoundAxiom))

/-- A universe level, followed by numerical trace codes for the declaration's header and body. The
body code is unused for axioms and quotient admission; generated inductive schemas need no trace fields. -/
abbrev Certificate := VLevel × Nat × Nat

/-- The closed judgment asserting that the declaration's type inhabits the supplied universe. -/
def headerJudgment (ci : VConstVal) (level : VLevel) : Judgment :=
  ⟨ci.uvars, [], ci.type, ci.type, .sort level⟩

/-- The closed judgment asserting that the declaration's value has its declared type. -/
def bodyJudgment (ci : VDefVal) : Judgment :=
  ⟨ci.uvars, [], ci.value, ci.value, ci.type⟩

/-- Check the header trace against the finite environment and the certificate's claimed universe. -/
def header (objects : List VObject) (ci : VConstVal) (c : Certificate) : Bool :=
  TraceCertificates.checkCode objects (headerJudgment ci c.1) c.2.1

/-- Check the body trace against the declared value and type in the finite environment. -/
def body (objects : List VObject) (ci : VDefVal) (c : Certificate) : Bool :=
  TraceCertificates.checkCode objects (bodyJudgment ci) c.2.2

/-- Verify the supported declaration's policy and typing obligations. Only the two proved inductive
schemas are accepted; other inductives and mutual definitions are rejected. -/
def check (objects : List VObject) (d : VDecl) (c : Certificate) : Bool :=
  match d with
  | .axiom ci => decide (DeclarationPolicy.AllowedAxiom ci) && header objects ci c
  | .def ci | .opaque ci | .example ci => header objects ci.toVConstVal c && body objects ci c
  | .quot => decide (lookupConstant objects ``Eq = some eqConst)
  | .induct d => (InductiveAdmissionChecker.recognize d).isSome
  | .mutualDef _ => false

/-- The semantic obligations checked by `check`: permitted axioms with well-typed headers, typed
definition bodies, quotient readiness, or a supported inductive schema. Unsupported entries
have false prerequisites. -/
def Prerequisites (env : VEnv) : VDecl → Prop
  | .axiom ci => DeclarationPolicy.AllowedAxiom ci ∧ ci.toVConstant.WF env
  | .def ci | .opaque ci | .example ci =>
      ci.toVConstant.WF env ∧ env.HasType ci.uvars [] ci.value ci.type
  | .quot => env.QuotReady
  | .induct d => ∃ s, d = InductiveAdmissionChecker.declaration s
  | .mutualDef _ => False

theorem header_correct (objects : List VObject) (ci : VConstVal) :
    (∃ c, header objects ci c = true) ↔ ci.toVConstant.WF (environment objects) := by
  constructor
  · rintro ⟨⟨level, code, unused⟩, h⟩
    exact ⟨level, (TraceCertificates.numerical_certificate_iff objects (headerJudgment ci level)).mp
      ⟨code, h⟩⟩
  · rintro ⟨level, ht⟩
    obtain ⟨code, hcode⟩ := (TraceCertificates.numerical_certificate_iff objects
      (headerJudgment ci level)).mpr ht
    exact ⟨(level, code, 0), hcode⟩

theorem definition_correct (objects : List VObject) (ci : VDefVal) :
    (∃ c, header objects ci.toVConstVal c = true ∧ body objects ci c = true) ↔
      ci.toVConstant.WF (environment objects) ∧
      (environment objects).HasType ci.uvars [] ci.value ci.type := by
  constructor
  · rintro ⟨c, ht, hv⟩
    exact ⟨(header_correct objects ci.toVConstVal).mp ⟨c, ht⟩,
      (TraceCertificates.numerical_certificate_iff objects (bodyJudgment ci)).mp ⟨c.2.2, hv⟩⟩
  · rintro ⟨ht, hv⟩
    obtain ⟨⟨level, typeCode, unused⟩, ht⟩ := (header_correct objects ci.toVConstVal).mpr ht
    obtain ⟨valueCode, hv⟩ :=
      (TraceCertificates.numerical_certificate_iff objects (bodyJudgment ci)).mpr hv
    exact ⟨(level, typeCode, valueCode), ht, hv⟩

theorem check_correct (objects : List VObject) (d : VDecl) :
    (∃ c, check objects d c = true) ↔ Prerequisites (environment objects) d := by
  cases d with
  | «axiom» ci =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, exists_and_left, Prerequisites]
    exact and_congr_right fun _ => header_correct objects ci
  | «def» ci => simpa [check, Prerequisites] using definition_correct objects ci
  | «opaque» ci => simpa [check, Prerequisites] using definition_correct objects ci
  | «example» ci => simpa [check, Prerequisites] using definition_correct objects ci
  | quot => simp [check, Prerequisites, VEnv.QuotReady, environment]
  | induct d =>
    simp only [check, Prerequisites, exists_const]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
      exact ⟨n, InductiveAdmissionChecker.recognize_sound hn⟩
    · rintro ⟨n, rfl⟩
      simp [InductiveAdmissionChecker.recognize_declaration]
  | mutualDef ds => simp [check, Prerequisites]

theorem step_sound {objects objects' : List VObject} {d : VDecl} {c : Certificate}
    (hc : check objects d c = true) (hu : update objects d = some objects') :
    SafeAdmission.Step (environment objects) d (environment objects') := by
  have hp := (check_correct objects d).mp ⟨c, hc⟩
  cases d with
  | «axiom» ci =>
    exact .admitAxiom hp.1 hp.2 (by rw [← addConstant_correct, show addConstant objects ci.name ci.toVConstant = some objects' from hu]; rfl)
  | «def» ci =>
    obtain ⟨middle, hm, rfl⟩ := Option.map_eq_some_iff.mp hu
    rw [equation_environment]
    exact .definition hp.1 hp.2 (by rw [← addConstant_correct, hm]; rfl)
  | «opaque» ci =>
    exact .admitOpaque hp.1 hp.2 (by rw [← addConstant_correct, show addConstant objects ci.name ci.toVConstant = some objects' from hu]; rfl)
  | «example» ci =>
    have : objects = objects' := Option.some.inj hu
    subst objects'
    exact .checkExample hp.1 hp.2
  | quot =>
    exact .quotient hp (by rw [← addQuotient_correct, show addQuotient objects = some objects' from hu]; rfl)
  | induct d =>
    obtain ⟨s, rfl⟩ := hp
    have hu' : InductiveAdmissionChecker.addFinite objects s = some objects' := by
      simpa [update] using hu
    cases s with
    | inl n =>
      apply SafeAdmission.Step.wrapper
      rw [← WrapperAdmission.addFinite_correct, show WrapperAdmission.addFinite objects n =
        some objects' from hu']
      rfl
    | inr n =>
      apply SafeAdmission.Step.unary
      rw [← UnaryInductiveAdmission.addFinite_correct, show UnaryInductiveAdmission.addFinite objects n =
        some objects' from hu']
      rfl
  | mutualDef ds => exact False.elim hp

theorem step_complete {objects : List VObject} {d : VDecl} {env' : VEnv}
    (h : SafeAdmission.Step (environment objects) d env') :
    ∃ c objects', check objects d c = true ∧ update objects d = some objects' ∧
      environment objects' = env' := by
  have hp : Prerequisites (environment objects) d := by
    cases h with
    | admitAxiom ha ht _ => exact ⟨ha, ht⟩
    | definition ht hv _ => exact ⟨ht, hv⟩
    | admitOpaque ht hv _ => exact ⟨ht, hv⟩
    | checkExample ht hv => exact ⟨ht, hv⟩
    | quotient hq _ => exact hq
    | @wrapper _ n _ => exact ⟨.inl n, rfl⟩
    | @unary _ n _ => exact ⟨.inr n, rfl⟩
  obtain ⟨c, hc⟩ := (check_correct objects d).mpr hp
  obtain ⟨os, hu, he⟩ := realize_step h
  exact ⟨c, os, hc, hu, he⟩

end VibeMath.Research.AdmissionCertificates
