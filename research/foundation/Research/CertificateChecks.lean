import Research.FiniteCertificates

/-!
# Kernel-evaluated examples of the finite certificate checker

These checks use ordinary proofs, not `native_decide`. In particular, the
same beta-reduction certificate is accepted with its constant declaration and
rejected when that declaration is absent. Universe checks exercise semantic
equivalence and scope separately. A build-time execution check additionally
exercises the compiled checker; it supplies no proof axiom.
-/

open Lean4Lean

namespace VibeMath.Research.CertificateChecks

open CoreCertificates FiniteCertificates

private def natType : VExpr := .const ``Nat []
private def zero : VExpr := .const ``Nat.zero []

/-- A two-premise certificate reducing the identity function applied to zero by the core beta rule. -/
def betaIdentity : Tree :=
  .two ⟨0, [], .beta natType (.bvar 0) natType zero⟩
    (.leaf ⟨0, [natType], .bvar 0 natType⟩)
    (.leaf ⟨0, [], .constant ``Nat.zero ⟨0, natType⟩ [] []⟩)

/-- The minimal `Nat` and `Nat.zero` headers needed by the beta-certificate fixture. -/
def numberDeclarations : List VObject :=
  [.const ``Nat ⟨0, .sort (.succ .zero)⟩, .const ``Nat.zero ⟨0, natType⟩]

theorem accepts_beta : FiniteCertificates.check numberDeclarations betaIdentity = true := by decide

theorem rejects_missing_constant : FiniteCertificates.check [] betaIdentity = false := by decide

/-- A sort-equivalence certificate for `imax u 0 = 0`, with an explicit universe-parameter bound. -/
def imaxZero (universes : Nat) : Tree :=
  .leaf ⟨universes, [], .sort (.imax (.param 0) .zero) .zero⟩

theorem accepts_semantic_level_equality : FiniteCertificates.check [] (imaxZero 1) = true := by
  apply (CoreCertificates.check_iff (environment []) (imaxZero 1)).mpr
  exact ⟨⟨⟨by decide, trivial⟩, trivial, VLevel.imax_zero⟩, rfl⟩

theorem rejects_out_of_scope_level : FiniteCertificates.check [] (imaxZero 0) = false := by
  decide

run_elab do
  let checks : List (String × Bool) := [
    ("beta reduction", FiniteCertificates.check numberDeclarations betaIdentity),
    ("missing declaration rejected", !FiniteCertificates.check [] betaIdentity),
    ("semantic universe equality", FiniteCertificates.check [] (imaxZero 1)),
    ("out-of-scope universe rejected", !FiniteCertificates.check [] (imaxZero 0))]
  for (name, passed) in checks do
    unless passed do throwError "Certificate execution check failed: {name}"
  Lean.logInfo "Four compiled certificate checks passed."

#print axioms accepts_beta
#print axioms accepts_semantic_level_equality

end VibeMath.Research.CertificateChecks
