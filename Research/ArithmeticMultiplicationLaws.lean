import Research.ArithmeticMultiplicationOne
import Research.BinaryEquality

/-! Multiplication's algebraic laws, derived by induction from its checked
computation equations and the checked addition laws. Exported proof bodies are
verified independently in the modeled theory before opaque admission. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticMultiplicationLaws

open NativeDeclarationData BetaTyping

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

open EqualityCombinators (transitivity symmetry)
open BinaryEquality (argument_left)
open ArithmeticMultiplicationRecursion (multiplication_zero multiplication_successor)
open ArithmeticAdditionZero (addition_zero)
open ArithmeticAdditionRecursion (addition_successor)

local notation "add_assoc" => ArithmeticAdditionLaws.associativity
local notation "add_comm" => ArithmeticAdditionLaws.commutativity

/-- Swap the final two summands by associativity and commutativity. -/
theorem add_swap (p q r : Nat) : Eq (Nat.add (Nat.add p q) r) (Nat.add (Nat.add p r) q) :=
  transitivity (add_assoc p q r)
    (transitivity (congrArg (Nat.add p) (add_comm q r))
      (@symmetry Nat (Nat.add (Nat.add p r) q) (Nat.add p (Nat.add r q)) (add_assoc p r q)))

/-- Zero in the first factor, proved by induction on the second factor. -/
theorem zero_left (n : Nat) : Eq (Nat.mul Nat.zero n) Nat.zero :=
  @Nat.rec (fun n => Eq (Nat.mul Nat.zero n) Nat.zero) (multiplication_zero Nat.zero)
    (fun n ih => transitivity (multiplication_successor Nat.zero n)
      (transitivity (addition_zero (Nat.mul Nat.zero n)) ih)) n

/-- The successor law also holds in the first factor. -/
theorem successor_left (a n : Nat) :
    Eq (Nat.mul (Nat.succ a) n) (Nat.add (Nat.mul a n) n) :=
  @Nat.rec (fun n => Eq (Nat.mul (Nat.succ a) n) (Nat.add (Nat.mul a n) n))
    (transitivity (multiplication_zero (Nat.succ a))
      (@symmetry Nat (Nat.add (Nat.mul a Nat.zero) Nat.zero) Nat.zero
        (transitivity (addition_zero (Nat.mul a Nat.zero)) (multiplication_zero a))))
    (fun n ih => transitivity (multiplication_successor (Nat.succ a) n)
      (transitivity (argument_left Nat.add (Nat.mul (Nat.succ a) n)
          (Nat.add (Nat.mul a n) n) (Nat.succ a) ih)
        (transitivity (addition_successor (Nat.add (Nat.mul a n) n) a)
          (transitivity (congrArg Nat.succ (add_swap (Nat.mul a n) n a))
            (transitivity
              (@symmetry Nat (Nat.add (Nat.add (Nat.mul a n) a) (Nat.succ n))
                (Nat.succ (Nat.add (Nat.add (Nat.mul a n) a) n))
                (addition_successor (Nat.add (Nat.mul a n) a) n))
              (argument_left Nat.add (Nat.add (Nat.mul a n) a) (Nat.mul a (Nat.succ n))
                (Nat.succ n)
                (@symmetry Nat (Nat.mul a (Nat.succ n)) (Nat.add (Nat.mul a n) a)
                  (multiplication_successor a n)))))))) n

/-- Multiplication commutes by induction and the two successor laws. -/
theorem commutativity (a b : Nat) : Eq (Nat.mul a b) (Nat.mul b a) :=
  @Nat.rec (fun b => Eq (Nat.mul a b) (Nat.mul b a))
    (transitivity (multiplication_zero a)
      (@symmetry Nat (Nat.mul Nat.zero a) Nat.zero (zero_left a)))
    (fun b ih => transitivity (multiplication_successor a b)
      (transitivity (argument_left Nat.add (Nat.mul a b) (Nat.mul b a) a ih)
        (@symmetry Nat (Nat.mul (Nat.succ b) a) (Nat.add (Nat.mul b a) a)
          (successor_left b a)))) b

/-- Multiplication distributes over a sum in the recursive factor. -/
theorem distributivity (a b c : Nat) :
    Eq (Nat.mul a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul a c)) :=
  @Nat.rec (fun c => Eq (Nat.mul a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul a c)))
    (transitivity (congrArg (Nat.mul a) (addition_zero b))
      (@symmetry Nat (Nat.add (Nat.mul a b) (Nat.mul a Nat.zero)) (Nat.mul a b)
        (transitivity (congrArg (Nat.add (Nat.mul a b)) (multiplication_zero a))
          (addition_zero (Nat.mul a b)))))
    (fun c ih => transitivity (congrArg (Nat.mul a) (addition_successor b c))
      (transitivity (multiplication_successor a (Nat.add b c))
        (transitivity (argument_left Nat.add (Nat.mul a (Nat.add b c))
            (Nat.add (Nat.mul a b) (Nat.mul a c)) a ih)
          (transitivity (add_assoc (Nat.mul a b) (Nat.mul a c) a)
            (congrArg (Nat.add (Nat.mul a b))
              (@symmetry Nat (Nat.mul a (Nat.succ c)) (Nat.add (Nat.mul a c) a)
                (multiplication_successor a c))))))) c

/-- Associativity is induction followed by the checked distributive law. -/
theorem associativity (a b c : Nat) :
    Eq (Nat.mul (Nat.mul a b) c) (Nat.mul a (Nat.mul b c)) :=
  @Nat.rec (fun c => Eq (Nat.mul (Nat.mul a b) c) (Nat.mul a (Nat.mul b c)))
    (transitivity (multiplication_zero (Nat.mul a b))
      (@symmetry Nat (Nat.mul a (Nat.mul b Nat.zero)) Nat.zero
        (transitivity (congrArg (Nat.mul a) (multiplication_zero b)) (multiplication_zero a))))
    (fun c ih => transitivity (multiplication_successor (Nat.mul a b) c)
      (transitivity (argument_left Nat.add (Nat.mul (Nat.mul a b) c)
          (Nat.mul a (Nat.mul b c)) (Nat.mul a b) ih)
        (transitivity
          (@symmetry Nat (Nat.mul a (Nat.add (Nat.mul b c) b))
            (Nat.add (Nat.mul a (Nat.mul b c)) (Nat.mul a b)) (distributivity a (Nat.mul b c) b))
          (congrArg (Nat.mul a)
            (@symmetry Nat (Nat.mul b (Nat.succ c)) (Nat.add (Nat.mul b c) b)
              (multiplication_successor b c)))))) c

/-- Rearrange three summands using the checked addition laws. This exports data for separate proof-body checking. -/
def swap : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationLaws.add_swap

/-- Zero in the first multiplication argument. This exports data for separate proof-body checking. -/
def zeroLeft : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationLaws.zero_left

/-- Successor in the first multiplication argument. This exports data for separate proof-body checking. -/
def successorLeft : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationLaws.successor_left

/-- Commutativity of multiplication. This exports data for separate proof-body checking. -/
def commutative : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationLaws.commutativity

/-- Distributivity of multiplication over addition. This exports data for separate proof-body checking. -/
def distributive : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationLaws.distributivity

/-- Associativity of multiplication. This exports data for separate proof-body checking. -/
def associative : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticMultiplicationLaws.associativity

theorem commutative_type : commutative.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulComm := rfl

theorem distributive_type : distributive.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.distr := rfl

theorem associative_type : associative.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulAssoc := rfl

variable {env : VEnv}
    (natLookup : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succLookup : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (addLookup : env.constants ``Nat.add = some NatAddDefinition.addition.toVConstant)
    (mulLookup : env.constants ``Nat.mul = some NatMulDefinition.multiplication.toVConstant)
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (congrLookup : env.constants ``congrArg = some ExtensionalityPrelude.congruence.toVConstant)
    (symLookup : env.constants EqualityCombinators.symmetryProof.name = some EqualityCombinators.symmetryProof.toVConstant)
    (transLookup : env.constants EqualityCombinators.transitivityProof.name = some EqualityCombinators.transitivityProof.toVConstant)
    (binaryLookup : env.constants BinaryEquality.declaration.name = some BinaryEquality.declaration.toVConstant)
    (addZeroLookup : env.constants ArithmeticAdditionZero.witness.name = some ArithmeticAdditionZero.witness.toVConstant)
    (addSuccLookup : env.constants ArithmeticAdditionRecursion.witness.name = some ArithmeticAdditionRecursion.witness.toVConstant)
    (addAssocLookup : env.constants ArithmeticAdditionLaws.associative.name = some ArithmeticAdditionLaws.associative.toVConstant)
    (addCommLookup : env.constants ArithmeticAdditionLaws.commutative.name = some ArithmeticAdditionLaws.commutative.toVConstant)
    (mulZeroLookup : env.constants ArithmeticMultiplicationRecursion.zeroProof.name = some ArithmeticMultiplicationRecursion.zeroProof.toVConstant)
    (mulSuccLookup : env.constants ArithmeticMultiplicationRecursion.successorProof.name = some ArithmeticMultiplicationRecursion.successorProof.toVConstant)
    (swapLookup : env.constants swap.name = some swap.toVConstant)
    (zeroLeftLookup : env.constants zeroLeft.name = some zeroLeft.toVConstant)
    (succLeftLookup : env.constants successorLeft.name = some successorLeft.toVConstant)
    (distrLookup : env.constants distributive.name = some distributive.toVConstant)

include natLookup addLookup eqLookup in
theorem swap_header : swap.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup addLookup congrLookup symLookup transLookup addAssocLookup addCommLookup in
theorem swap_body : env.HasType swap.uvars [] swap.value swap.type := by beta_type

include natLookup zeroLookup mulLookup eqLookup in
theorem zeroLeft_header : zeroLeft.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup mulLookup addLookup eqLookup transLookup
    mulZeroLookup mulSuccLookup addZeroLookup in
theorem zeroLeft_body : env.HasType zeroLeft.uvars [] zeroLeft.value zeroLeft.type := by beta_type

include natLookup succLookup mulLookup addLookup eqLookup in
theorem successorLeft_header : successorLeft.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup mulLookup addLookup eqLookup congrLookup
    symLookup transLookup binaryLookup addZeroLookup addSuccLookup mulZeroLookup mulSuccLookup swapLookup in
theorem successorLeft_body : env.HasType successorLeft.uvars [] successorLeft.value successorLeft.type := by beta_type

include natLookup mulLookup eqLookup in
theorem commutative_header : commutative.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup mulLookup addLookup eqLookup transLookup
    symLookup binaryLookup mulZeroLookup mulSuccLookup zeroLeftLookup succLeftLookup in
theorem commutative_body : env.HasType commutative.uvars [] commutative.value commutative.type := by beta_type

include natLookup addLookup mulLookup eqLookup in
theorem distributive_header : distributive.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup mulLookup addLookup eqLookup congrLookup
    transLookup symLookup binaryLookup mulZeroLookup mulSuccLookup addZeroLookup addSuccLookup addAssocLookup in
theorem distributive_body : env.HasType distributive.uvars [] distributive.value distributive.type := by beta_type

include natLookup mulLookup eqLookup in
theorem associative_header : associative.toVConstant.WF env := ⟨_, by beta_type⟩

include natLookup zeroLookup succLookup recLookup mulLookup addLookup eqLookup congrLookup
    transLookup symLookup binaryLookup mulZeroLookup mulSuccLookup distrLookup in
theorem associative_body : env.HasType associative.uvars [] associative.value associative.type := by beta_type

/-- Admit `BinaryEquality.declaration` after checking its header and complete proof body. -/
def binaryObjects : List VObject := OpaqueAdmission.output ArithmeticMultiplicationOne.objects BinaryEquality.declaration

theorem binary_step : SafeAdmission.Step (FiniteCertificates.environment ArithmeticMultiplicationOne.objects)
    (.opaque BinaryEquality.declaration) (FiniteCertificates.environment binaryObjects) :=
  OpaqueAdmission.step _ _ (by apply BinaryEquality.header; rfl) (by apply BinaryEquality.body <;> rfl) rfl

/-- Admit `swap` after checking its header and complete proof body. -/
def swapObjects : List VObject := OpaqueAdmission.output binaryObjects swap

theorem swap_step : SafeAdmission.Step (FiniteCertificates.environment binaryObjects)
    (.opaque swap) (FiniteCertificates.environment swapObjects) :=
  OpaqueAdmission.step _ _ (by apply swap_header <;> rfl) (by apply swap_body <;> rfl) rfl

/-- Admit `zeroLeft` after checking its header and complete proof body. -/
def zeroObjects : List VObject := OpaqueAdmission.output swapObjects zeroLeft

theorem zeroLeft_step : SafeAdmission.Step (FiniteCertificates.environment swapObjects)
    (.opaque zeroLeft) (FiniteCertificates.environment zeroObjects) :=
  OpaqueAdmission.step _ _ (by apply zeroLeft_header <;> rfl) (by apply zeroLeft_body <;> rfl) rfl

/-- Admit `successorLeft` after checking its header and complete proof body. -/
def successorObjects : List VObject := OpaqueAdmission.output zeroObjects successorLeft

theorem successorLeft_step : SafeAdmission.Step (FiniteCertificates.environment zeroObjects)
    (.opaque successorLeft) (FiniteCertificates.environment successorObjects) :=
  OpaqueAdmission.step _ _ (by apply successorLeft_header <;> rfl) (by apply successorLeft_body <;> rfl) rfl

/-- Admit `commutative` after checking its header and complete proof body. -/
def commutativeObjects : List VObject := OpaqueAdmission.output successorObjects commutative

theorem commutative_step : SafeAdmission.Step (FiniteCertificates.environment successorObjects)
    (.opaque commutative) (FiniteCertificates.environment commutativeObjects) :=
  OpaqueAdmission.step _ _ (by apply commutative_header <;> rfl) (by apply commutative_body <;> rfl) rfl

/-- Admit `distributive` after checking its header and complete proof body. -/
def distributiveObjects : List VObject := OpaqueAdmission.output commutativeObjects distributive

theorem distributive_step : SafeAdmission.Step (FiniteCertificates.environment commutativeObjects)
    (.opaque distributive) (FiniteCertificates.environment distributiveObjects) :=
  OpaqueAdmission.step _ _ (by apply distributive_header <;> rfl) (by apply distributive_body <;> rfl) rfl

/-- Admit `associative` after checking its header and complete proof body. -/
def objects : List VObject := OpaqueAdmission.output distributiveObjects associative

theorem associative_step : SafeAdmission.Step (FiniteCertificates.environment distributiveObjects)
    (.opaque associative) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (by apply associative_header <;> rfl) (by apply associative_body <;> rfl) rfl

/-- Every helper and algebraic law enters through checked opaque admission. -/
theorem history : SafeAdmission.History (FiniteCertificates.environment ArithmeticMultiplicationOne.objects)
    [.opaque BinaryEquality.declaration, .opaque swap, .opaque zeroLeft, .opaque successorLeft,
      .opaque commutative, .opaque distributive, .opaque associative]
    (FiniteCertificates.environment objects) :=
  .cons binary_step (.cons swap_step (.cons zeroLeft_step (.cons successorLeft_step
    (.cons commutative_step (.cons distributive_step (.cons associative_step .nil))))))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ArithmeticMultiplicationOne.base_ordered

/-- The `mulComm` witness has exactly Foundation's translated type. -/
theorem mulComm : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulComm) := by
  refine ⟨.const commutative.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const commutative.name [])
      (commutative.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← commutative_type]
  simpa [commutative, VExpr.instL, VLevel.inst] using hc

/-- The `distr` witness has exactly Foundation's translated type. -/
theorem distr : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.distr) := by
  refine ⟨.const distributive.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const distributive.name [])
      (distributive.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← distributive_type]
  simpa [distributive, VExpr.instL, VLevel.inst] using hc

/-- The `mulAssoc` witness has exactly Foundation's translated type. -/
theorem mulAssoc : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.mulAssoc) := by
  refine ⟨.const associative.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const associative.name [])
      (associative.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← associative_type]
  simpa [associative, VExpr.instL, VLevel.inst] using hc

/-- Preserve every earlier arithmetic witness through the checked algebraic extension. -/
theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticMultiplicationOne.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, checked.mono history.monotone⟩

end VibeMath.Research.ArithmeticMultiplicationLaws
