import Research.ArithmeticAdditionLaws

/-! Supply the successor/addition bridge by a checked proof, removing the need
for its extra object-arithmetic axiom. The modeled declaration uses `Nat.add_one`,
the name required by the arithmetic interface, with our explicitly checked body.
This does not claim to reproduce the native library theorem's proof term. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticAdditionOne

open NativeDeclarationData BetaTyping

set_option maxRecDepth 12000
set_option maxHeartbeats 300000

/-- Addition by one is the successor equation followed by the zero equation. -/
theorem addition_one (n : Nat) : Eq (Nat.add n (Nat.succ Nat.zero)) (Nat.succ n) :=
  @EqualityCombinators.transitivity Nat
    (Nat.add n (Nat.succ Nat.zero)) (Nat.succ (Nat.add n Nat.zero)) (Nat.succ n)
    (ArithmeticAdditionRecursion.addition_successor n Nat.zero)
    (@congrArg Nat Nat (Nat.add n Nat.zero) n Nat.succ (ArithmeticAdditionZero.addition_zero n))

/-- Export only data; the modeled proof is checked independently below. -/
def proof : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionOne.addition_one

/-- Install the proved type under the arithmetic interface's required name. -/
def declaration : VDefVal := { proof with name := ``Nat.add_one }

theorem exact_header : declaration.toVConstant = ⟨0, EqualityRules.addOneType⟩ := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)
    (transitivityLookup : env.constants EqualityCombinators.transitivityProof.name =
      some EqualityCombinators.transitivityProof.toVConstant)
    (addZeroLookup : env.constants ArithmeticAdditionZero.witness.name =
      some ArithmeticAdditionZero.witness.toVConstant)
    (addSuccLookup : env.constants ArithmeticAdditionRecursion.witness.name =
      some ArithmeticAdditionRecursion.witness.toVConstant)

include natLookup zeroLookup succLookup addLookup eqLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup addLookup congrLookup
    transitivityLookup addZeroLookup addSuccLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by beta_type

/-- The bridge enters as an opaque theorem with a checked body. -/
def objects : List VObject := OpaqueAdmission.output ArithmeticAdditionLaws.objects declaration

theorem step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticAdditionLaws.objects)
    (.opaque declaration) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (header rfl rfl rfl rfl rfl)
    (body rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  step.ordered ArithmeticAdditionLaws.base_ordered

/-- The arithmetic interface's exact bridge lookup is now supplied without an arithmetic axiom. -/
theorem addOne : (FiniteCertificates.environment objects).constants ``Nat.add_one =
    some ⟨0, EqualityRules.addOneType⟩ := rfl

/-- Carry all previously constructed arithmetic witnesses into the bridge environment. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticAdditionLaws.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono step.monotone⟩

end VibeMath.Research.ArithmeticAdditionOne
