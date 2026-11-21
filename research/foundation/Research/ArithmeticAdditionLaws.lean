import Research.ArithmeticAdditionRecursion
import Research.EqualityCombinators

/-! Associativity and commutativity of native addition, proved by natural-number
induction from its two checked computation equations. Equality transport supplies
all rewrites; each exported proof is checked again in the modeled theory. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticAdditionLaws

open NativeDeclarationData BetaTyping
open EqualityCombinators (symmetry transitivity)
open ArithmeticAdditionZero (addition_zero)
open ArithmeticAdditionRecursion (addition_successor)

set_option maxRecDepth 12000
set_option maxHeartbeats 300000

/-- Induction moves a zero from the recursive argument to the first argument. -/
theorem zero_add (n : Nat) : Eq (Nat.add Nat.zero n) n :=
  @Nat.rec (fun n => Eq (Nat.add Nat.zero n) n) (addition_zero Nat.zero)
    (fun n ih => transitivity (addition_successor Nat.zero n) (congrArg Nat.succ ih)) n

/-- The corresponding successor law for the first argument. -/
theorem succ_add (a n : Nat) : Eq (Nat.add (Nat.succ a) n) (Nat.succ (Nat.add a n)) :=
  @Nat.rec (fun n => Eq (Nat.add (Nat.succ a) n) (Nat.succ (Nat.add a n)))
    (transitivity (addition_zero (Nat.succ a)) (@symmetry Nat (Nat.succ (Nat.add a Nat.zero)) (Nat.succ a)
      (@congrArg Nat Nat (Nat.add a Nat.zero) a Nat.succ (addition_zero a))))
    (fun n ih => transitivity (addition_successor (Nat.succ a) n)
      (transitivity (congrArg Nat.succ ih)
        (@congrArg Nat Nat (Nat.succ (Nat.add a n)) (Nat.add a (Nat.succ n)) Nat.succ
          (@symmetry Nat (Nat.add a (Nat.succ n)) (Nat.succ (Nat.add a n))
            (addition_successor a n))))) n

/-- Associativity follows by induction on the final summand. -/
theorem associativity (a b c : Nat) :
    Eq (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) :=
  @Nat.rec (fun c => Eq (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)))
    (transitivity (addition_zero (Nat.add a b))
      (@symmetry Nat (Nat.add a (Nat.add b Nat.zero)) (Nat.add a b)
        (@congrArg Nat Nat (Nat.add b Nat.zero) b (Nat.add a) (addition_zero b))))
    (fun c ih => transitivity (addition_successor (Nat.add a b) c)
      (transitivity (congrArg Nat.succ ih)
        (transitivity (@symmetry Nat (Nat.add a (Nat.succ (Nat.add b c)))
          (Nat.succ (Nat.add a (Nat.add b c))) (addition_successor a (Nat.add b c)))
          (@congrArg Nat Nat (Nat.succ (Nat.add b c)) (Nat.add b (Nat.succ c)) (Nat.add a)
            (@symmetry Nat (Nat.add b (Nat.succ c)) (Nat.succ (Nat.add b c))
              (addition_successor b c)))))) c

/-- Commutativity uses the successor law on both sides of the equality. -/
theorem commutativity (a b : Nat) : Eq (Nat.add a b) (Nat.add b a) :=
  @Nat.rec (fun b => Eq (Nat.add a b) (Nat.add b a))
    (transitivity (addition_zero a) (@symmetry Nat (Nat.add Nat.zero a) a (zero_add a)))
    (fun b ih => transitivity (addition_successor a b)
      (transitivity (congrArg Nat.succ ih) (@symmetry Nat (Nat.add (Nat.succ b) a) (Nat.succ (Nat.add b a)) (succ_add b a)))) b

/-- Exported left-zero proof; admission still requires the modeled body check. -/
def zeroLeft : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionLaws.zero_add
/-- Exported left-successor proof. -/
def successorLeft : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionLaws.succ_add
/-- Exported associativity proof, at the exact translated arithmetic type. -/
def associative : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionLaws.associativity
/-- Exported commutativity proof, at the exact translated arithmetic type. -/
def commutative : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticAdditionLaws.commutativity

theorem associative_type : associative.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addAssoc := rfl

theorem commutative_type : commutative.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addComm := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)
    (symmetryLookup : env.constants EqualityCombinators.symmetryProof.name =
      some EqualityCombinators.symmetryProof.toVConstant)
    (transitivityLookup : env.constants EqualityCombinators.transitivityProof.name =
      some EqualityCombinators.transitivityProof.toVConstant)
    (addZeroLookup : env.constants ArithmeticAdditionZero.witness.name =
      some ArithmeticAdditionZero.witness.toVConstant)
    (addSuccLookup : env.constants ArithmeticAdditionRecursion.witness.name =
      some ArithmeticAdditionRecursion.witness.toVConstant)
    (zeroLeftLookup : env.constants zeroLeft.name = some zeroLeft.toVConstant)
    (succLeftLookup : env.constants successorLeft.name = some successorLeft.toVConstant)

include natLookup zeroLookup addLookup eqLookup in
theorem zeroLeft_header : zeroLeft.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup succLookup addLookup eqLookup in
theorem successorLeft_header : successorLeft.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup addLookup eqLookup in
theorem associative_header : associative.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup addLookup eqLookup in
theorem commutative_header : commutative.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup addLookup eqLookup congrLookup
    transitivityLookup addZeroLookup addSuccLookup in
theorem zeroLeft_body : env.HasType zeroLeft.uvars [] zeroLeft.value zeroLeft.type := by beta_type

include natLookup zeroLookup succLookup recLookup addLookup eqLookup congrLookup
    symmetryLookup transitivityLookup addZeroLookup addSuccLookup in
theorem successorLeft_body :
    env.HasType successorLeft.uvars [] successorLeft.value successorLeft.type := by beta_type

include natLookup zeroLookup succLookup recLookup addLookup eqLookup congrLookup
    symmetryLookup transitivityLookup addZeroLookup addSuccLookup in
theorem associative_body :
    env.HasType associative.uvars [] associative.value associative.type := by beta_type

include natLookup zeroLookup succLookup recLookup addLookup eqLookup congrLookup
    symmetryLookup transitivityLookup addZeroLookup addSuccLookup zeroLeftLookup succLeftLookup in
theorem commutative_body :
    env.HasType commutative.uvars [] commutative.value commutative.type := by beta_type

/-- Extend the preceding environment with the body-checked `EqualityCombinators.symmetryProof` theorem. -/
def symmetryObjects : List VObject := OpaqueAdmission.output ArithmeticAdditionRecursion.objects EqualityCombinators.symmetryProof

theorem symmetry_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticAdditionRecursion.objects)
    (.opaque EqualityCombinators.symmetryProof) (FiniteCertificates.environment symmetryObjects) :=
  OpaqueAdmission.step _ _ (EqualityCombinators.symmetry_header rfl)
    (EqualityCombinators.symmetry_body rfl rfl rfl) rfl

/-- Extend the preceding environment with the body-checked `EqualityCombinators.transitivityProof` theorem. -/
def equalityObjects : List VObject := OpaqueAdmission.output symmetryObjects EqualityCombinators.transitivityProof

theorem transitivity_step : SafeAdmission.Step (FiniteCertificates.environment symmetryObjects)
    (.opaque EqualityCombinators.transitivityProof) (FiniteCertificates.environment equalityObjects) :=
  OpaqueAdmission.step _ _ (EqualityCombinators.transitivity_header rfl)
    (EqualityCombinators.transitivity_body rfl rfl) rfl

/-- Extend the preceding environment with the body-checked `zeroLeft` theorem. -/
def zeroLeftObjects : List VObject := OpaqueAdmission.output equalityObjects zeroLeft

theorem zeroLeft_step : SafeAdmission.Step (FiniteCertificates.environment equalityObjects)
    (.opaque zeroLeft) (FiniteCertificates.environment zeroLeftObjects) :=
  OpaqueAdmission.step _ _ (zeroLeft_header rfl rfl rfl rfl)
    (zeroLeft_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

/-- Extend the preceding environment with the body-checked `successorLeft` theorem. -/
def successorLeftObjects : List VObject := OpaqueAdmission.output zeroLeftObjects successorLeft

theorem successorLeft_step : SafeAdmission.Step (FiniteCertificates.environment zeroLeftObjects)
    (.opaque successorLeft) (FiniteCertificates.environment successorLeftObjects) :=
  OpaqueAdmission.step _ _ (successorLeft_header rfl rfl rfl rfl)
    (successorLeft_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

/-- Extend the preceding environment with the body-checked `associative` theorem. -/
def associativeObjects : List VObject := OpaqueAdmission.output successorLeftObjects associative

theorem associative_step : SafeAdmission.Step (FiniteCertificates.environment successorLeftObjects)
    (.opaque associative) (FiniteCertificates.environment associativeObjects) :=
  OpaqueAdmission.step _ _ (associative_header rfl rfl rfl)
    (associative_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

/-- Extend the preceding environment with the body-checked `commutative` theorem. -/
def objects : List VObject := OpaqueAdmission.output associativeObjects commutative

theorem commutative_step : SafeAdmission.Step (FiniteCertificates.environment associativeObjects)
    (.opaque commutative) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (commutative_header rfl rfl rfl)
    (commutative_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

/-- All six helper and arithmetic declarations enter through checked opaque admission. -/
theorem history : SafeAdmission.History
    (FiniteCertificates.environment ArithmeticAdditionRecursion.objects)
    [.opaque EqualityCombinators.symmetryProof, .opaque EqualityCombinators.transitivityProof,
      .opaque zeroLeft, .opaque successorLeft, .opaque associative, .opaque commutative]
    (FiniteCertificates.environment objects) :=
  .cons symmetry_step (.cons transitivity_step (.cons zeroLeft_step
    (.cons successorLeft_step (.cons associative_step (.cons commutative_step .nil)))))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticAdditionRecursion.base_ordered

/-- Preserve every earlier witness through the checked declaration history. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticAdditionZero.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono (VEnv.LE.trans ArithmeticAdditionRecursion.step.monotone history.monotone)⟩

/-- The `addAssoc` witness has exactly Foundation's translated arithmetic type. -/
theorem addAssoc : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addAssoc) := by
  refine ⟨.const associative.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const associative.name [])
      (associative.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← associative_type]
  simpa [associative, VExpr.instL, VLevel.inst] using hc

/-- The `addComm` witness has exactly Foundation's translated arithmetic type. -/
theorem addComm : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.addComm) := by
  refine ⟨.const commutative.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const commutative.name [])
      (commutative.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← commutative_type]
  simpa [commutative, VExpr.instL, VLevel.inst] using hc

end VibeMath.Research.ArithmeticAdditionLaws
