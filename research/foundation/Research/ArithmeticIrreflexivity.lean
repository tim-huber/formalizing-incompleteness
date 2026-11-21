import Research.NatPredecessor

/-! Irreflexivity of native natural-number strict order. The proof descends
through successors using the checked predecessor equations, and rules out the
zero case using the checked constructor discriminator. -/

open Lean4Lean

namespace VibeMath.Research.ArithmeticIrreflexivity

open NativeDeclarationData NatOrderProofs LogicalAdmission BetaTyping
open NatPredecessor (predecessor)
open NatZeroTest (isZero)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Transport a predicate backwards along equality, using only equality elimination. -/
theorem cast_back (p : Nat → Prop) (a b : Nat) (e : Eq a b) (h : p b) : p a :=
  @Eq.ndrec Nat a (fun b => p b → p a) (fun h => h) b e h

/-- The predecessor never exceeds the original number. -/
theorem pred_le (n : Nat) : Nat.le (predecessor n) n :=
  @Nat.rec (fun n => Nat.le (predecessor n) n)
    (cast_back (fun k => Nat.le k Nat.zero) (predecessor Nat.zero) Nat.zero
      NatPredecessor.at_zero (@Nat.le.refl Nat.zero))
    (fun n _ => cast_back (fun k => Nat.le k (Nat.succ n))
      (predecessor (Nat.succ n)) n (NatPredecessor.at_successor n)
      (@Nat.le.step n n (@Nat.le.refl n))) n

/-- Taking predecessors preserves a non-strict inequality. -/
theorem pred_mono (n m : Nat) (h : Nat.le n m) : Nat.le (predecessor n) (predecessor m) :=
  NatLeInduction.induction n (fun k => Nat.le (predecessor n) (predecessor k))
    (@Nat.le.refl (predecessor n))
    (fun k hk _ => cast_back (fun j => Nat.le (predecessor n) j)
      (predecessor (Nat.succ k)) k (NatPredecessor.at_successor k)
      (ArithmeticTransitivity.le_trans (predecessor n) n k (pred_le n) hk)) m h

/-- Cancel successors on both sides of a non-strict inequality. -/
theorem cancel_successors (n m : Nat) (h : Nat.le (Nat.succ n) (Nat.succ m)) : Nat.le n m :=
  @Eq.ndrec Nat (predecessor (Nat.succ m)) (fun k => Nat.le n k)
    (@Eq.ndrec Nat (predecessor (Nat.succ n)) (fun k => Nat.le k (predecessor (Nat.succ m)))
      (pred_mono (Nat.succ n) (Nat.succ m) h) n (NatPredecessor.at_successor n))
    m (NatPredecessor.at_successor m)

/-- A number above a nonzero number is itself nonzero. -/
theorem not_zero_of_le (n m : Nat) (h : Nat.le n m) :
    (isZero n → False) → isZero m → False :=
  NatLeInduction.induction n (fun k => (isZero n → False) → isZero k → False)
    (fun hn => hn) (fun k _ _ _ hk => NatZeroTest.rejects_successor k hk) m h

/-- No successor lies below zero. -/
theorem succ_not_le_zero (n : Nat) (h : Nat.le (Nat.succ n) Nat.zero) : False :=
  not_zero_of_le (Nat.succ n) Nat.zero h
    (NatZeroTest.rejects_successor n) NatZeroTest.accepts_zero

/-- Repeated predecessor cancellation reduces an impossible bound to the zero case. -/
theorem no_succ_le_self (n : Nat) : Nat.le (Nat.succ n) n → False :=
  @Nat.rec (fun n => Nat.le (Nat.succ n) n → False) (succ_not_le_zero Nat.zero)
    (fun n ih h => ih (cancel_successors (Nat.succ n) n h)) n

/-- Native strict order is irreflexive. -/
theorem irreflexivity (n : Nat) (h : Nat.lt n n) : False := no_succ_le_self n h

/-- Exported proof syntax for `cast_back`, independently checked below. -/
def castBack : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.cast_back

/-- Exported proof syntax for `pred_le`, independently checked below. -/
def predecessorLe : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.pred_le

/-- Exported proof syntax for `pred_mono`, independently checked below. -/
def predecessorMonotone : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.pred_mono

/-- Exported proof syntax for `cancel_successors`, independently checked below. -/
def cancellation : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.cancel_successors

/-- Exported proof syntax for `not_zero_of_le`, independently checked below. -/
def nonzero : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.not_zero_of_le

/-- Exported proof syntax for `succ_not_le_zero`, independently checked below. -/
def zeroBound : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.succ_not_le_zero

/-- Exported proof syntax for `no_succ_le_self`, independently checked below. -/
def successorBound : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.no_succ_le_self

/-- Exported proof syntax for `irreflexivity`, independently checked below. -/
def witness : VDefVal := nativeTheorem% VibeMath.Research.ArithmeticIrreflexivity.irreflexivity

theorem witness_type : witness.type =
    LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltIrrefl := rfl

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (zeroLookup : env.constants ``Nat.zero = some NatAdmission.zeroConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (recLookup : env.constants ``Nat.rec = some NatAdmission.recConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)
    (ltLookup : env.constants ``Nat.lt = some NatLtDefinition.lessThan.toVConstant)
    (reflLe : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (stepLe : env.constants ``Nat.le.step = some NatLeAdmission.stepConstant)
    (eqLookup : env.constants ``Eq = some eqConstant)
    (ndrecLookup : env.constants ``Eq.ndrec = some LogicalDefinitions.ndrec.toVConstant)
    (falseLookup : env.constants ``False = some falseConstant)
    (inductionLookup : env.constants NatLeInduction.declaration.name =
      some NatLeInduction.declaration.toVConstant)
    (transLookup : env.constants ArithmeticTransitivity.transitivity.name =
      some ArithmeticTransitivity.transitivity.toVConstant)
    (predLookup : env.constants NatPredecessor.declaration.name =
      some NatPredecessor.declaration.toVConstant)
    (predZero : env.constants NatPredecessor.zeroEquality.name =
      some NatPredecessor.zeroEquality.toVConstant)
    (predSucc : env.constants NatPredecessor.succEquality.name =
      some NatPredecessor.succEquality.toVConstant)
    (testLookup : env.constants NatZeroTest.declaration.name = some NatZeroTest.declaration.toVConstant)
    (acceptLookup : env.constants NatZeroTest.acceptance.name = some NatZeroTest.acceptance.toVConstant)
    (rejectLookup : env.constants NatZeroTest.rejection.name = some NatZeroTest.rejection.toVConstant)
    (castBackLookup : env.constants castBack.name = some castBack.toVConstant)
    (predecessorLeLookup : env.constants predecessorLe.name = some predecessorLe.toVConstant)
    (predecessorMonotoneLookup : env.constants predecessorMonotone.name = some predecessorMonotone.toVConstant)
    (cancellationLookup : env.constants cancellation.name = some cancellation.toVConstant)
    (nonzeroLookup : env.constants nonzero.name = some nonzero.toVConstant)
    (zeroBoundLookup : env.constants zeroBound.name = some zeroBound.toVConstant)
    (successorBoundLookup : env.constants successorBound.name = some successorBound.toVConstant)
    (witnessLookup : env.constants witness.name = some witness.toVConstant)

include nat eqLookup in
theorem castBack_header : castBack.toVConstant.WF env := ⟨_, by beta_type⟩

include nat eqLookup ndrecLookup in
theorem castBack_body : env.HasType castBack.uvars [] castBack.value castBack.type := by beta_type

include nat leLookup predLookup in
theorem predecessorLe_header : predecessorLe.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup leLookup reflLe stepLe predLookup predZero predSucc
    castBackLookup in
theorem predecessorLe_body :
    env.HasType predecessorLe.uvars [] predecessorLe.value predecessorLe.type := by beta_type

include nat leLookup predLookup in
theorem predecessorMonotone_header : predecessorMonotone.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup reflLe predLookup predSucc castBackLookup predecessorLeLookup
    inductionLookup transLookup in
theorem predecessorMonotone_body :
    env.HasType predecessorMonotone.uvars [] predecessorMonotone.value predecessorMonotone.type := by beta_type

include nat succ leLookup in
theorem cancellation_header : cancellation.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup ndrecLookup predLookup predSucc predecessorMonotoneLookup in
theorem cancellation_body :
    env.HasType cancellation.uvars [] cancellation.value cancellation.type := by beta_type

include nat leLookup testLookup falseLookup in
theorem nonzero_header : nonzero.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup testLookup falseLookup inductionLookup rejectLookup in
theorem nonzero_body : env.HasType nonzero.uvars [] nonzero.value nonzero.type := by beta_type

include nat zeroLookup succ leLookup falseLookup in
theorem zeroBound_header : zeroBound.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ leLookup rejectLookup acceptLookup nonzeroLookup in
theorem zeroBound_body : env.HasType zeroBound.uvars [] zeroBound.value zeroBound.type := by beta_type

include nat succ leLookup falseLookup in
theorem successorBound_header : successorBound.toVConstant.WF env := ⟨_, by beta_type⟩

include nat zeroLookup succ recLookup leLookup falseLookup zeroBoundLookup cancellationLookup in
theorem successorBound_body :
    env.HasType successorBound.uvars [] successorBound.value successorBound.type := by beta_type

include nat ltLookup falseLookup in
theorem witness_header : witness.toVConstant.WF env := ⟨_, by beta_type⟩

include nat succ leLookup ltLookup successorBoundLookup in
theorem witness_body (ordered : env.Ordered)
    (equation : env.defeqs NatLtDefinition.lessThan.toDefEq) :
    env.HasType witness.uvars [] witness.value witness.type := by
  refine VEnv.HasType.lam (by beta_type) (VEnv.HasType.lam (by beta_type) ?_)
  have hh : env.HasType 0 [lt (.bvar 0) (.bvar 0), number] (.bvar 0)
      (le (successor (.bvar 1)) (.bvar 1)) :=
    convert (by beta_type)
      (unfold_lt nat succ leLookup ordered equation (by beta_type) (by beta_type))
  have hf : env.HasType 0 [lt (.bvar 0) (.bvar 0), number]
      (.app (.const successorBound.name []) (.bvar 1))
      (.forallE (le (successor (.bvar 1)) (.bvar 1)) (.const ``False [])) := by beta_type
  exact VEnv.HasType.app hf hh

/-- Check the body of `castBack` before adding its opaque theorem header. -/
def castBackObjects : List VObject := OpaqueAdmission.output NatPredecessor.objects castBack

/-- Check the body of `predecessorLe` before adding its opaque theorem header. -/
def predecessorLeObjects : List VObject := OpaqueAdmission.output castBackObjects predecessorLe

/-- Check the body of `predecessorMonotone` before adding its opaque theorem header. -/
def predecessorMonotoneObjects : List VObject :=
  OpaqueAdmission.output predecessorLeObjects predecessorMonotone

/-- Check the body of `cancellation` before adding its opaque theorem header. -/
def cancellationObjects : List VObject := OpaqueAdmission.output predecessorMonotoneObjects cancellation

/-- Check the body of `nonzero` before adding its opaque theorem header. -/
def nonzeroObjects : List VObject := OpaqueAdmission.output cancellationObjects nonzero

/-- Check the body of `zeroBound` before adding its opaque theorem header. -/
def zeroBoundObjects : List VObject := OpaqueAdmission.output nonzeroObjects zeroBound

/-- Check the body of `successorBound` before adding its opaque theorem header. -/
def successorBoundObjects : List VObject := OpaqueAdmission.output zeroBoundObjects successorBound

/-- Check the body of `witness` before adding its opaque theorem header. -/
def objects : List VObject := OpaqueAdmission.output successorBoundObjects witness

theorem castBack_step : SafeAdmission.Step (FiniteCertificates.environment NatPredecessor.objects)
    (.opaque castBack) (FiniteCertificates.environment castBackObjects) :=
  OpaqueAdmission.step _ _ (castBack_header rfl rfl)
    (castBack_body rfl rfl rfl) rfl

theorem predecessorLe_step : SafeAdmission.Step (FiniteCertificates.environment castBackObjects)
    (.opaque predecessorLe) (FiniteCertificates.environment predecessorLeObjects) :=
  OpaqueAdmission.step _ _ (predecessorLe_header rfl rfl rfl)
    (predecessorLe_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem predecessorMonotone_step : SafeAdmission.Step (FiniteCertificates.environment predecessorLeObjects)
    (.opaque predecessorMonotone) (FiniteCertificates.environment predecessorMonotoneObjects) :=
  OpaqueAdmission.step _ _ (predecessorMonotone_header rfl rfl rfl)
    (predecessorMonotone_body rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem cancellation_step : SafeAdmission.Step (FiniteCertificates.environment predecessorMonotoneObjects)
    (.opaque cancellation) (FiniteCertificates.environment cancellationObjects) :=
  OpaqueAdmission.step _ _ (cancellation_header rfl rfl rfl)
    (cancellation_body rfl rfl rfl rfl rfl rfl rfl) rfl

theorem nonzero_step : SafeAdmission.Step (FiniteCertificates.environment cancellationObjects)
    (.opaque nonzero) (FiniteCertificates.environment nonzeroObjects) :=
  OpaqueAdmission.step _ _ (nonzero_header rfl rfl rfl rfl)
    (nonzero_body rfl rfl rfl rfl rfl rfl rfl) rfl

theorem zeroBound_step : SafeAdmission.Step (FiniteCertificates.environment nonzeroObjects)
    (.opaque zeroBound) (FiniteCertificates.environment zeroBoundObjects) :=
  OpaqueAdmission.step _ _ (zeroBound_header rfl rfl rfl rfl rfl)
    (zeroBound_body rfl rfl rfl rfl rfl rfl rfl) rfl

theorem successorBound_step : SafeAdmission.Step (FiniteCertificates.environment zeroBoundObjects)
    (.opaque successorBound) (FiniteCertificates.environment successorBoundObjects) :=
  OpaqueAdmission.step _ _ (successorBound_header rfl rfl rfl rfl)
    (successorBound_body rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem successorBound_ordered : (FiniteCertificates.environment successorBoundObjects).Ordered :=
  successorBound_step.ordered (zeroBound_step.ordered (nonzero_step.ordered
    (cancellation_step.ordered (predecessorMonotone_step.ordered
      (predecessorLe_step.ordered (castBack_step.ordered NatPredecessor.base_ordered))))))

theorem witness_step : SafeAdmission.Step (FiniteCertificates.environment successorBoundObjects)
    (.opaque witness) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (witness_header rfl rfl rfl)
    (witness_body rfl rfl rfl rfl rfl successorBound_ordered (by decide)) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment NatPredecessor.objects)
    [.opaque castBack, .opaque predecessorLe, .opaque predecessorMonotone, .opaque cancellation,
      .opaque nonzero, .opaque zeroBound, .opaque successorBound, .opaque witness]
    (FiniteCertificates.environment objects) :=
  .cons castBack_step (.cons predecessorLe_step (.cons predecessorMonotone_step
    (.cons cancellation_step (.cons nonzero_step (.cons zeroBound_step
      (.cons successorBound_step (.cons witness_step .nil)))))))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered NatPredecessor.base_ordered

/-- A sixth arithmetic witness, at exactly the translated PA-minus type. -/
theorem ltIrrefl : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltIrrefl) := by
  refine ⟨.const witness.name [], ?_⟩
  have hc : (FiniteCertificates.environment objects).HasType 0 [] (.const witness.name [])
      (witness.type.instL []) := VEnv.HasType.const rfl (by simp) rfl
  rw [← witness_type]
  simpa [witness, VExpr.instL, VLevel.inst] using hc

private theorem previous {p : VExpr}
    (h : LeanTarget.Provable (FiniteCertificates.environment ArithmeticTrichotomy.objects) p) :
    LeanTarget.Provable (FiniteCertificates.environment objects) p := by
  obtain ⟨proof, checked⟩ := h
  exact ⟨proof, ((checked.mono NatZeroTest.history.monotone).mono
    NatPredecessor.history.monotone).mono history.monotone⟩

/-- Preserve the earlier `zeroLe` witness through the checked extension. -/
theorem zeroLe : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLe) :=
  previous ArithmeticTrichotomy.zeroLe

/-- Preserve the earlier `zeroLtOne` witness through the checked extension. -/
theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) :=
  previous ArithmeticTrichotomy.zeroLtOne

/-- Preserve the earlier `ltTrans` witness through the checked extension. -/
theorem ltTrans : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTrans) :=
  previous ArithmeticTrichotomy.ltTrans

/-- Preserve the earlier `oneLeOfZeroLt` witness through the checked extension. -/
theorem oneLeOfZeroLt : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.oneLeOfZeroLt) :=
  previous ArithmeticTrichotomy.oneLeOfZeroLt

/-- Preserve the earlier `ltTri` witness through the checked extension. -/
theorem ltTri : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.ltTri) :=
  previous ArithmeticTrichotomy.ltTri

end VibeMath.Research.ArithmeticIrreflexivity
