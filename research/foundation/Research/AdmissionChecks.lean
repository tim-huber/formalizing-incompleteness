import Research.ExtensionEnumeration

/-!
Checks of declaration admission: an explicit closed identity proof is accepted,
while a forged classical axiom, raw mutual recursion, and duplicate declaration
names are rejected. Numerical certificates are obtained by encoding the supplied
proof trees; no object-level proof is inferred from a native theorem.
-/

open Lean4Lean

namespace VibeMath.Research.AdmissionChecks

open CoreSteps CoreCertificates FiniteCertificates AdmissionCertificates

private def prop : VExpr := .sort .zero
private def identityType : VExpr := .forallE prop (.forallE (.bvar 0) (.bvar 1))

/-- A closed polymorphic identity on propositions, used as a successful declaration-admission
example. -/
def identity : VDefVal :=
  { name := `VibeMathCheckedIdentity, uvars := 0, type := identityType,
    value := .lam prop (.lam (.bvar 0) (.bvar 0)) }

/-- A core derivation tree showing that the identity declaration's header is a type. -/
def identityHeader : Tree :=
  .two ⟨0, [], .forallType prop prop
      (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1))
      (.succ .zero) (.imax .zero .zero)⟩
    (.leaf ⟨0, [], .sort .zero .zero⟩)
    (.two ⟨0, [prop], .forallType (.bvar 0) (.bvar 0) (.bvar 1) (.bvar 1) .zero .zero⟩
      (.leaf ⟨0, [prop], .bvar 0 prop⟩)
      (.leaf ⟨0, [.bvar 0, prop], .bvar 1 prop⟩))

/-- A core derivation tree typing the two nested lambdas of the identity declaration. -/
def identityBody : Tree :=
  .two ⟨0, [], .lambda prop prop (.lam (.bvar 0) (.bvar 0))
      (.lam (.bvar 0) (.bvar 0)) (.forallE (.bvar 0) (.bvar 1)) (.succ .zero)⟩
    (.leaf ⟨0, [], .sort .zero .zero⟩)
    (.two ⟨0, [prop], .lambda (.bvar 0) (.bvar 0) (.bvar 0) (.bvar 0) (.bvar 1) .zero⟩
      (.leaf ⟨0, [prop], .bvar 0 prop⟩)
      (.leaf ⟨0, [.bvar 0, prop], .bvar 0 (.bvar 1)⟩))

theorem identity_header_valid : identityHeader.Valid (environment []) := by
  simp [identityHeader, Tree.Valid, Step.Conditions, Rule.Conditions, Step.premises,
    Rule.premises, Tree.conclusion, Step.conclusion, Rule.conclusion, prop, lookup,
    VExpr.lift, VExpr.liftN]
  exact ⟨trivial, by rfl⟩

theorem identity_body_valid : identityBody.Valid (environment []) := by
  simp [identityBody, Tree.Valid, Step.Conditions, Rule.Conditions, Step.premises,
    Rule.premises, Tree.conclusion, Step.conclusion, Rule.conclusion, prop, lookup,
    VExpr.lift, VExpr.liftN]
  exact ⟨trivial, by rfl⟩

private theorem encoded_tree {os : List VObject} {t : Tree}
    (h : t.Valid (environment os)) :
    TraceCertificates.checkCode os t.conclusion (Encodable.encode (TraceCertificates.flatten t)) = true :=
  (TraceCertificates.checkCode_iff _ _ _).mpr
    ⟨_, Encodable.decode₂_encode _, TraceCertificates.flatten_valid h,
      TraceCertificates.flatten_conclusion _⟩

/-- The identity's universe and encoded header/body traces, ready for the executable admission
checker. -/
def identityCertificate : AdmissionCertificates.Certificate :=
  (.imax (.succ .zero) (.imax .zero .zero),
    Encodable.encode (TraceCertificates.flatten identityHeader),
    Encodable.encode (TraceCertificates.flatten identityBody))

theorem accepts_identity : AdmissionCertificates.check [] (.def identity) identityCertificate = true := by
  change (header [] identity.toVConstVal identityCertificate && body [] identity identityCertificate) = true
  rw [Bool.and_eq_true]
  exact ⟨encoded_tree identity_header_valid, encoded_tree identity_body_valid⟩

/-- The identity's constant header and defining equation, expected after successful admission. -/
def identityObjects : List VObject :=
  [.defeq identity.toDefEq, .const identity.name identity.toVConstant]

theorem runs_identity :
    AdmissionHistory.run [] [(.def identity, identityCertificate)] = some identityObjects := by
  simp [AdmissionHistory.run, AdmissionHistory.advance, accepts_identity]
  rfl

theorem identity_admissible :
    SafeAdmission.History (environment []) [.def identity] (environment identityObjects) :=
  AdmissionHistory.sound runs_identity

/-- A negative fixture: the trusted name `propext` attached to the wrong type. -/
def forgedPropExt : VConstVal := { name := ``propext, uvars := 0, type := prop }

/-- A negative fixture: the trusted name `Quot.sound` attached to the wrong type. -/
def forgedQuotSound : VConstVal := { name := ``Quot.sound, uvars := 1, type := prop }

/-- A negative fixture retaining the quotient axiom's type but falsifying its universe-parameter
count. -/
def wrongQuotSoundUniverses : VConstVal := { DeclarationPolicy.quotSoundAxiom with uvars := 0 }

theorem allows_standard_quotient_axiom :
    DeclarationPolicy.AllowedAxiom DeclarationPolicy.quotSoundAxiom := .inr (.inr rfl)

theorem rejects_forged_quotient_axiom (os : List VObject) (c : AdmissionCertificates.Certificate) :
    AdmissionCertificates.check os (.axiom forgedQuotSound) c = false := by
  have h : ¬ DeclarationPolicy.AllowedAxiom forgedQuotSound := by decide
  simp [AdmissionCertificates.check, h]

theorem rejects_wrong_quotient_universes (os : List VObject) (c : AdmissionCertificates.Certificate) :
    AdmissionCertificates.check os (.axiom wrongQuotSoundUniverses) c = false := by
  have h : ¬ DeclarationPolicy.AllowedAxiom wrongQuotSoundUniverses := by decide
  simp [AdmissionCertificates.check, h]

theorem rejects_forged_axiom (os : List VObject) (c : AdmissionCertificates.Certificate) :
    AdmissionCertificates.check os (.axiom forgedPropExt) c = false := by
  have h : ¬ DeclarationPolicy.AllowedAxiom forgedPropExt := by decide
  simp [AdmissionCertificates.check, h]

theorem rejects_raw_mutual (os : List VObject) (ds : List VDefVal)
    (c : AdmissionCertificates.Certificate) :
    AdmissionHistory.advance os (.mutualDef ds, c) = none := rfl

theorem rejects_duplicate (c : AdmissionCertificates.Certificate) :
    AdmissionHistory.advance identityObjects (.def identity, c) = none := by
  unfold AdmissionHistory.advance
  split
  · rfl
  · rfl

run_elab do
  let checks : List (String × Bool) := [
    ("identity header", FiniteCertificates.check [] identityHeader),
    ("identity body", FiniteCertificates.check [] identityBody),
    ("forged axiom rejected", !AdmissionCertificates.check [] (.axiom forgedPropExt) (.zero, 0, 0)),
    ("duplicate name rejected", (FiniteAdmission.update identityObjects (.def identity)).isNone),
    ("standard quotient axiom allowed", decide (DeclarationPolicy.AllowedAxiom DeclarationPolicy.quotSoundAxiom)),
    ("forged quotient axiom rejected", !AdmissionCertificates.check [] (.axiom forgedQuotSound) (.zero, 0, 0)),
    ("wrong quotient universe count rejected", !AdmissionCertificates.check [] (.axiom wrongQuotSoundUniverses) (.zero, 0, 0))]
  for (name, passed) in checks do
    unless passed do throwError "Declaration execution check failed: {name}"
  Lean.logInfo "Seven compiled declaration checks passed."

end VibeMath.Research.AdmissionChecks
