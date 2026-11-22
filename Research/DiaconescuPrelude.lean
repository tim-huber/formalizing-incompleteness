import Research.ChoiceCongruence

/-! Constructive propositional steps in Diaconescu's argument. -/

open Lean4Lean

namespace VibeMath.Research.DiaconescuPrelude

open NativeDeclarationData LogicalAdmission BetaTyping

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem separate (a b : Prop) (ha : a = True) (hb : b = False) (h : a = b) : False :=
  @Eq.ndrec Prop True (fun r => r) True.intro False
    (@Eq.ndrec Prop a (fun r => r = False)
      (@Eq.ndrec Prop b (fun r => a = r) h False hb) True ha)

theorem split (p a b : Prop) (ha : a = True ∨ p) (hb : b = False ∨ p) :
    (a = b → False) ∨ p :=
  Or.elim ha
    (fun hat => Or.elim hb
      (fun hbf => Or.inl (fun hab => separate a b hat hbf hab))
      (fun hp => Or.inr hp))
    (fun hp => Or.inr hp)

theorem conclude (p a b : Prop) (h : (a = b → False) ∨ p) (hp : p → a = b) :
    p ∨ (p → False) :=
  Or.elim h (fun hn => Or.inr (fun h => hn (hp h))) (fun h => Or.inl h)

/-- Core declaration data exported from `VibeMath.Research.DiaconescuPrelude.separate`. Its header
and body require separate admission proofs. -/
def separation : VDefVal := nativeTheorem% VibeMath.Research.DiaconescuPrelude.separate
/-- Core declaration data exported from `VibeMath.Research.DiaconescuPrelude.split`. Its header and
body require separate admission proofs. -/
def splitting : VDefVal := nativeTheorem% VibeMath.Research.DiaconescuPrelude.split
/-- Core declaration data exported from `VibeMath.Research.DiaconescuPrelude.conclude`. Its header
and body require separate admission proofs. -/
def conclusion : VDefVal := nativeTheorem% VibeMath.Research.DiaconescuPrelude.conclude

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (trueLookup : env.constants ``True = some trueConstant)
    (trueIntroLookup : env.constants ``True.intro = some trueIntroConstant)
    (falseLookup : env.constants ``False = some falseConstant)
    (ndrecLookup : env.constants ``Eq.ndrec = some LogicalDefinitions.ndrec.toVConstant)
    (orLookup : env.constants ``Or = some orConstant)
    (inlLookup : env.constants ``Or.inl = some orLeftConstant)
    (inrLookup : env.constants ``Or.inr = some orRightConstant)
    (elimLookup : env.constants ``Or.elim = some LogicalEliminators.orElim.toVConstant)
    (separateLookup : env.constants separation.name = some separation.toVConstant)

include eqLookup trueLookup falseLookup in
theorem separation_header : separation.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup trueLookup trueIntroLookup falseLookup ndrecLookup in
theorem separation_body : env.HasType separation.uvars [] separation.value separation.type := by beta_type

include eqLookup trueLookup falseLookup orLookup in
theorem splitting_header : splitting.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup trueLookup falseLookup orLookup inlLookup inrLookup elimLookup separateLookup in
theorem splitting_body : env.HasType splitting.uvars [] splitting.value splitting.type := by beta_type

include eqLookup falseLookup orLookup in
theorem conclusion_header : conclusion.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup falseLookup orLookup inlLookup inrLookup elimLookup in
theorem conclusion_body : env.HasType conclusion.uvars [] conclusion.value conclusion.type := by beta_type

/-- Extend `ChoiceCongruence.objects` with the opaque constant `separation`, without adding a
reduction equation. -/
def separationObjects : List VObject := OpaqueAdmission.output ChoiceCongruence.objects separation
/-- Extend `separationObjects` with the opaque constant `splitting`, without adding a reduction
equation. -/
def splittingObjects : List VObject := OpaqueAdmission.output separationObjects splitting
/-- Extend `splittingObjects` with the opaque constant `conclusion`, without adding a reduction
equation. -/
def objects : List VObject := OpaqueAdmission.output splittingObjects conclusion

theorem separation_step : SafeAdmission.Step (FiniteCertificates.environment ChoiceCongruence.objects)
    (.opaque separation) (FiniteCertificates.environment separationObjects) :=
  OpaqueAdmission.step _ _ (separation_header rfl rfl rfl) (separation_body rfl rfl rfl rfl rfl) rfl

theorem splitting_step : SafeAdmission.Step (FiniteCertificates.environment separationObjects)
    (.opaque splitting) (FiniteCertificates.environment splittingObjects) :=
  OpaqueAdmission.step _ _ (splitting_header rfl rfl rfl rfl)
    (splitting_body rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem conclusion_step : SafeAdmission.Step (FiniteCertificates.environment splittingObjects)
    (.opaque conclusion) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (conclusion_header rfl rfl rfl)
    (conclusion_body rfl rfl rfl rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment ChoiceCongruence.objects)
    [.opaque separation, .opaque splitting, .opaque conclusion] (FiniteCertificates.environment objects) :=
  .cons separation_step (.cons splitting_step (.cons conclusion_step .nil))

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered ChoiceCongruence.base_ordered

end VibeMath.Research.DiaconescuPrelude
