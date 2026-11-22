import Research.ClassicalAdmission
import Research.AxiomAdmission

/-!
Construct the three exact standard axiom declarations and the quotient
primitives in a finite ordered environment. Quot.sound is admitted separately
from quotient initialization, matching Lean's Prelude. No classical theorem
is granted as an extra axiom.
-/

open Lean4Lean

namespace VibeMath.Research.ClassicalAxioms

open DeclarationPolicy ClassicalAdmission NativeDeclarationData

theorem propExt_header {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (iffLookup : env.constants ``Iff = some iffConstant) :
    propExtAxiom.toVConstant.WF env := ⟨_, by type_tac⟩

theorem choice_header {env : VEnv}
    (nonemptyLookup : env.constants ``Nonempty = some nonemptyConstant) :
    choiceAxiom.toVConstant.WF env := ⟨_, by type_tac⟩

theorem quotSound_header {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (quotLookup : env.constants ``Quot = some quotConst)
    (mkLookup : env.constants ``Quot.mk = some quotMkConst) :
    quotSoundAxiom.toVConstant.WF env := ⟨_, by type_tac⟩

theorem propExt_native_header : propExtAxiom.toVConstant = (nativeConstant% propext) := rfl
theorem choice_native_header : choiceAxiom.toVConstant = (nativeConstant% Classical.choice) := rfl
theorem quotSound_native_header : quotSoundAxiom.toVConstant = (nativeConstant% Quot.sound) := rfl

/-- Extend `ClassicalAdmission.objects` with the explicit object-axiom header `propExtAxiom`. -/
def propExtObjects : List VObject := AxiomAdmission.output ClassicalAdmission.objects propExtAxiom
/-- Extend `propExtObjects` with the explicit object-axiom header `choiceAxiom`. -/
def choiceObjects : List VObject := AxiomAdmission.output propExtObjects choiceAxiom

theorem propExt_step : SafeAdmission.Step (FiniteCertificates.environment ClassicalAdmission.objects)
    (.axiom propExtAxiom) (FiniteCertificates.environment propExtObjects) :=
  AxiomAdmission.step _ _ (.inl rfl) (propExt_header rfl rfl) rfl

theorem choice_step : SafeAdmission.Step (FiniteCertificates.environment propExtObjects)
    (.axiom choiceAxiom) (FiniteCertificates.environment choiceObjects) :=
  AxiomAdmission.step _ _ (.inr (.inl rfl)) (choice_header rfl) rfl

/-- Extend the choice-axiom environment with quotient formation, construction, elimination, and the
quotient reduction equation. -/
def quotientObjects : List VObject :=
  [.defeq quotDefEq, .const ``Quot.ind quotIndConst, .const ``Quot.lift quotLiftConst,
    .const ``Quot.mk quotMkConst, .const ``Quot quotConst] ++ choiceObjects

theorem quotient_added : (FiniteCertificates.environment choiceObjects).addQuot =
    some (FiniteCertificates.environment quotientObjects) := by
  rw [← FiniteAdmission.addQuotient_correct]
  rfl

theorem quotient_step : SafeAdmission.Step (FiniteCertificates.environment choiceObjects)
    .quot (FiniteCertificates.environment quotientObjects) :=
  .quotient rfl quotient_added

/-- Extend `quotientObjects` with the explicit object-axiom header `quotSoundAxiom`. -/
def objects : List VObject := AxiomAdmission.output quotientObjects quotSoundAxiom

theorem quotSound_step : SafeAdmission.Step (FiniteCertificates.environment quotientObjects)
    (.axiom quotSoundAxiom) (FiniteCertificates.environment objects) :=
  AxiomAdmission.step _ _ (.inr (.inr rfl)) (quotSound_header rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ClassicalAdmission.objects)
    [.axiom propExtAxiom, .axiom choiceAxiom, .quot, .axiom quotSoundAxiom]
    (FiniteCertificates.environment objects) :=
  .cons propExt_step (.cons choice_step (.cons quotient_step (.cons quotSound_step .nil)))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ClassicalAdmission.base_ordered

theorem extends_logic : FiniteCertificates.environment LogicalEliminators.objects ≤
    FiniteCertificates.environment objects :=
  VEnv.LE.trans ClassicalAdmission.extends_logic history.monotone

theorem propExt_lookup : (FiniteCertificates.environment objects).constants ``propext =
    some propExtAxiom.toVConstant := rfl
theorem choice_lookup : (FiniteCertificates.environment objects).constants ``Classical.choice =
    some choiceAxiom.toVConstant := rfl
theorem quotSound_lookup : (FiniteCertificates.environment objects).constants ``Quot.sound =
    some quotSoundAxiom.toVConstant := rfl

end VibeMath.Research.ClassicalAxioms
