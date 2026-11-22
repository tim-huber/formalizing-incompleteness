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
body code is unused for axioms and quotient admission. For inductives the first
numerical field selects zero for schemas, odd codes for normalized assembly, and positive even codes for converted assembly. -/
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

/-- Verify the supported declaration's policy and typing obligations. Inductive checks
select the closed schema catalog or a certified normalized or converted rule; mutual definitions are rejected. -/
def check (objects : List VObject) (d : VDecl) (c : Certificate) : Bool :=
  match d with
  | .axiom ci => decide (DeclarationPolicy.AllowedAxiom ci) && header objects ci c
  | .def ci | .opaque ci | .example ci => header objects ci.toVConstVal c && body objects ci c
  | .quot => decide (lookupConstant objects ``Eq = some eqConst)
  | .induct d => if c.2.1 = 0 then (InductiveAdmissionChecker.recognize d).isSome
      else (certifiedUpdate objects (.induct d) c.2.1).isSome
  | .mutualDef _ => false

/-- The semantic obligations checked by `check`: permitted axioms with well-typed headers, typed
definition bodies, quotient readiness, a closed inductive schema, or an entire normalized or converted step. Unsupported entries
have false prerequisites. -/
def Prerequisites (env : VEnv) : VDecl → Prop
  | .axiom ci => DeclarationPolicy.AllowedAxiom ci ∧ ci.toVConstant.WF env
  | .def ci | .opaque ci | .example ci =>
      ci.toVConstant.WF env ∧ env.HasType ci.uvars [] ci.value ci.type
  | .quot => env.QuotReady
  | .induct d => (∃ s, d = InductiveAdmissionChecker.declaration s) ∨
      (∃ env', NormalizedInductiveAdmission.Step env d env') ∨
      ∃ env', ConvertedInductiveAdmission.Step env d env'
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
    constructor
    · rintro ⟨c, hc⟩
      simp only [check] at hc
      split at hc
      · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
        exact Or.inl ⟨s, InductiveAdmissionChecker.recognize_sound hs⟩
      · rename_i hz
        obtain ⟨os, ho⟩ := Option.isSome_iff_exists.mp hc
        simp only [certifiedUpdate, hz, ↓reduceIte] at ho
        split at ho
        · exact Or.inr (Or.inl ⟨_, NormalizedInductiveAdmission.admit_sound ho⟩)
        · exact Or.inr (Or.inr ⟨_, ConvertedInductiveAdmission.admit_sound ho⟩)
    · intro hp
      rcases hp with ⟨s, rfl⟩ | ⟨env', h⟩ | ⟨env', h⟩
      · exact ⟨(.zero, 0, 0), by simp [check, InductiveAdmissionChecker.recognize_declaration]⟩
      · obtain ⟨code, os, ha, _⟩ := NormalizedInductiveAdmission.admit_complete h
        exact ⟨(.zero, 2 * code + 1, 0), by simp [check, ha]⟩
      · obtain ⟨code, os, ha, _⟩ := ConvertedInductiveAdmission.admit_complete h
        exact ⟨(.zero, 2 * code + 2, 0), by simp [check, ha]⟩
  | mutualDef ds => simp [check, Prerequisites]

theorem step_sound {objects objects' : List VObject} {d : VDecl} {c : Certificate}
    (hc : check objects d c = true) (hu : certifiedUpdate objects d c.2.1 = some objects') :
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
    by_cases hz : c.2.1 = 0
    · have hr : (InductiveAdmissionChecker.recognize d).isSome = true := by
        simpa only [check, hz, ↓reduceIte] using hc
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hr
      have hd := InductiveAdmissionChecker.recognize_sound hs
      subst d
      have hu' : InductiveAdmissionChecker.addFinite objects s = some objects' := by
        simpa [certifiedUpdate, hz, update] using hu
      cases s with
      | inl n =>
        apply SafeAdmission.Step.wrapper
        rw [← WrapperAdmission.addFinite_correct, show WrapperAdmission.addFinite objects n =
          some objects' from hu']
        rfl
      | inr s =>
        cases s with
        | inl n =>
          apply SafeAdmission.Step.unary
          rw [← UnaryInductiveAdmission.addFinite_correct,
            show UnaryInductiveAdmission.addFinite objects n = some objects' from hu']
          rfl
        | inr n =>
          apply SafeAdmission.Step.polynomial
          rw [← PolynomialAdmission.addFinite_correct,
            show PolynomialAdmission.addFinite objects n = some objects' from hu']
          rfl
    · simp only [certifiedUpdate, hz, ↓reduceIte] at hu
      split at hu
      · exact .normalized (NormalizedInductiveAdmission.admit_sound hu)
      · exact .converted (ConvertedInductiveAdmission.admit_sound hu)
  | mutualDef ds => exact False.elim hp

/-- The semantic obligations of every admitted declaration, including both general inductive branches. -/
theorem prerequisites {env env' : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env') : Prerequisites env d := by
  cases h with
  | admitAxiom ha ht _ => exact ⟨ha, ht⟩
  | definition ht hv _ => exact ⟨ht, hv⟩
  | admitOpaque ht hv _ => exact ⟨ht, hv⟩
  | checkExample ht hv => exact ⟨ht, hv⟩
  | quotient hq _ => exact hq
  | @wrapper _ n _ => exact Or.inl ⟨.inl n, rfl⟩
  | @unary _ n _ => exact Or.inl ⟨.inr (.inl n), rfl⟩
  | @polynomial _ n _ => exact Or.inl ⟨.inr (.inr n), rfl⟩
  | normalized h => exact Or.inr (Or.inl ⟨_, h⟩)
  | converted h => exact Or.inr (Or.inr ⟨_, h⟩)

theorem induct_check_of_update {objects objects' : List VObject} {d : VInductDecl} {code : Nat}
    (h : certifiedUpdate objects (.induct d) code = some objects') :
    check objects (.induct d) (.zero, code, 0) = true := by
  by_cases hz : code = 0
  · have hu : update objects (.induct d) = some objects' := by
      simpa only [certifiedUpdate, hz, ↓reduceIte] using h
    obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp hu
    simp only [check, hz, ↓reduceIte, hs, Option.isSome_some]
  · simp only [check, hz, ↓reduceIte, h, Option.isSome_some]

theorem step_complete {objects : List VObject} {d : VDecl} {env' : VEnv}
    (h : SafeAdmission.Step (environment objects) d env') :
    ∃ c objects', check objects d c = true ∧ certifiedUpdate objects d c.2.1 = some objects' ∧
      environment objects' = env' := by
  have hp := prerequisites h
  obtain ⟨code, os, hu, he⟩ := realize_step h
  cases d with
  | induct d => exact ⟨(.zero, code, 0), os, induct_check_of_update hu, hu, he⟩
  | _ =>
    obtain ⟨c, hc⟩ := (check_correct objects _).mpr hp
    exact ⟨c, os, hc, hu, he⟩

end VibeMath.Research.AdmissionCertificates
