import Research.LogicalDefinitions
import Research.ExistentialRules
import Research.NatOrderProofs

/-!
Construct proofs of the exact native Or.elim and Exists.elim propositions
using their primitive recursors. These opaque declarations expose only their
headers: no equation equating them to these proof bodies is stored. This avoids
requiring private compiled matchers merely to choose a proof of the same theorem.
-/

open Lean4Lean

namespace VibeMath.Research.LogicalEliminators

open NativeDeclarationData LogicalAdmission BetaTyping

/-- The `Or.elim` header and core body, implemented by `Or.rec` with a constant proposition motive. -/
def orElim : VDefVal :=
  { name := ``Or.elim, uvars := 0, type := (nativeConstant% Or.elim).type,
    value := vexpr(fun {a b c : Prop} (h : Or a b) (l : a → c) (r : b → c) =>
      @Or.rec a b (fun _ => c) (fun ha => l ha) (fun hb => r hb) h) }

theorem orElim_header {env : VEnv}
    (orLookup : env.constants ``Or = some orConstant) :
    orElim.toVConstant.WF env := ⟨_, by type_tac⟩

theorem orElim_body {env : VEnv}
    (orLookup : env.constants ``Or = some orConstant)
    (leftLookup : env.constants ``Or.inl = some orLeftConstant)
    (rightLookup : env.constants ``Or.inr = some orRightConstant)
    (recLookup : env.constants ``Or.rec = some orRecConstant) :
    env.HasType orElim.uvars [] orElim.value orElim.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
      (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)))))
  let disjunction := LeanSyntax.binary ``Or
  let Γ := [.forallE (.bvar 3) (.bvar 3), .forallE (.bvar 3) (.bvar 2),
    disjunction (.bvar 2) (.bvar 1), .sort .zero, .sort .zero, .sort .zero]
  let motive := VExpr.lam (disjunction (.bvar 5) (.bvar 4)) (.bvar 4)
  have hc : env.HasType 0 Γ (.const ``Or.rec []) orRecConstant.type := by type_tac
  have ha := VEnv.HasType.app (a := .bvar 5) hc (by type_tac)
  have hb := VEnv.HasType.app (a := .bvar 4) ha (by type_tac)
  have hm := VEnv.HasType.app (a := motive) hb (by type_tac)
  have hl : env.HasType 0 Γ (.lam (.bvar 5) (.app (.bvar 2) (.bvar 0)))
      (.forallE (.bvar 5)
        (.app (.lam (disjunction (.bvar 6) (.bvar 5)) (.bvar 5))
          (.app (.app (.app (.const ``Or.inl []) (.bvar 6)) (.bvar 5)) (.bvar 0)))) := by
    refine VEnv.HasType.lam (by type_tac) ?_
    exact type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have hr : env.HasType 0 Γ (.lam (.bvar 4) (.app (.bvar 1) (.bvar 0)))
      (.forallE (.bvar 4)
        (.app (.lam (disjunction (.bvar 6) (.bvar 5)) (.bvar 5))
          (.app (.app (.app (.const ``Or.inr []) (.bvar 6)) (.bvar 5)) (.bvar 0)))) := by
    refine VEnv.HasType.lam (by type_tac) ?_
    exact type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have happ := VEnv.HasType.app (a := .bvar 2) (VEnv.HasType.app (VEnv.HasType.app hm hl) hr) (by type_tac)
  exact convert happ (by
    refine VEnv.IsDefEq.beta (B := .sort .zero) ?_ ?_ <;> type_tac)

/-- Extend `LogicalDefinitions.objects` with the opaque constant `orElim`, without adding a
reduction equation. -/
def orObjects : List VObject := OpaqueAdmission.output LogicalDefinitions.objects orElim

theorem orElim_step : SafeAdmission.Step (FiniteCertificates.environment LogicalDefinitions.objects)
    (.opaque orElim) (FiniteCertificates.environment orObjects) :=
  OpaqueAdmission.step _ _ (orElim_header rfl) (orElim_body rfl rfl rfl rfl) rfl

/-- The universe-polymorphic `Exists.elim` declaration, implemented by its primitive recursor with a
constant proposition motive. -/
def existsElim : VDefVal :=
  { name := ``Exists.elim, uvars := 1, type := (nativeConstant% Exists.elim).type,
    value := vexpr(fun {α : Sort u} {p : α → Prop} {b : Prop}
      (h : ∃ x, p x) (f : (a : α) → p a → b) =>
        @Exists.rec α p (fun _ => b) (fun a ha => f a ha) h) }

theorem existsElim_header {env : VEnv}
    (existsLookup : env.constants ``Exists = some existsConstant) :
    existsElim.toVConstant.WF env := ⟨_, by type_tac⟩

theorem existsElim_body {env : VEnv}
    (existsLookup : env.constants ``Exists = some existsConstant)
    (introLookup : env.constants ``Exists.intro = some existsIntroConstant)
    (recLookup : env.constants ``Exists.rec = some existsRecConstant) :
    env.HasType existsElim.uvars [] existsElim.value existsElim.type := by
  refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
    (VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac)
      (VEnv.HasType.lam (by type_tac) ?_))))
  let existential := fun α p => VExpr.app (.app (.const ``Exists [.param 0]) α) p
  let Γ := [.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0)) (.bvar 3)),
    existential (.bvar 2) (.lam (.bvar 2) (.app (.bvar 2) (.bvar 0))), .sort .zero,
    .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
  let motive := VExpr.lam (existential (.bvar 4) (.bvar 3)) (.bvar 3)
  have hc : env.HasType 1 Γ (.const ``Exists.rec [.param 0])
      (existsRecConstant.type.instL [.param 0]) := by type_tac
  have hα := VEnv.HasType.app (a := .bvar 4) hc (by type_tac)
  have hp := VEnv.HasType.app (a := .bvar 3) hα (by type_tac)
  have hm := VEnv.HasType.app (a := motive) hp (by type_tac)
  have hb : env.HasType 1 Γ
      (.lam (.bvar 4) (.lam (.app (.bvar 4) (.bvar 0))
        (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))
      (.forallE (.bvar 4) (.forallE (.app (.bvar 4) (.bvar 0))
        (.app (.lam (existential (.bvar 6) (.bvar 5)) (.bvar 5))
          (.app (.app (.app (.app (.const ``Exists.intro [.param 0])
            (.bvar 6)) (.bvar 5)) (.bvar 1)) (.bvar 0))))) := by
    refine VEnv.HasType.lam (by type_tac) (VEnv.HasType.lam (by type_tac) ?_)
    exact type_at_beta (by type_tac) (by type_tac) (by type_tac)
  have hex : env.HasType 1 Γ (.app (.const ``Exists [.param 0]) (.bvar 4))
      (.forallE (.forallE (.bvar 4) (.sort .zero)) (.sort .zero)) := by type_tac
  have hη : env.IsDefEq 1 Γ
      (existential (.bvar 4) (.lam (.bvar 4) (.app (.bvar 4) (.bvar 0))))
      (existential (.bvar 4) (.bvar 3)) (.sort .zero) :=
    VEnv.IsDefEq.appDF hex (VEnv.IsDefEq.eta
      (by type_tac : env.HasType 1 Γ (.bvar 3) (.forallE (.bvar 4) (.sort .zero))))
  have hmajor := convert (by type_tac : env.HasType 1 Γ (.bvar 1)
    (existential (.bvar 4) (.lam (.bvar 4) (.app (.bvar 4) (.bvar 0))))) hη
  have happ := VEnv.HasType.app (VEnv.HasType.app hm hb) hmajor
  exact convert happ (by
    exact VEnv.IsDefEq.beta (B := .sort .zero) (by type_tac) hmajor)

/-- Extend `orObjects` with the opaque constant `existsElim`, without adding a reduction equation. -/
def objects : List VObject := OpaqueAdmission.output orObjects existsElim

theorem existsElim_step : SafeAdmission.Step (FiniteCertificates.environment orObjects)
    (.opaque existsElim) (FiniteCertificates.environment objects) :=
  OpaqueAdmission.step _ _ (existsElim_header rfl) (existsElim_body rfl rfl rfl) rfl

theorem history : SafeAdmission.History (FiniteCertificates.environment LogicalDefinitions.objects)
    [.opaque orElim, .opaque existsElim] (FiniteCertificates.environment objects) :=
  .cons orElim_step (.cons existsElim_step .nil)

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  history.ordered LogicalDefinitions.base_ordered

theorem arithmetic_signature : LeanTyping.Signature (FiniteCertificates.environment objects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem orElim_lookup : (FiniteCertificates.environment objects).constants ``Or.elim =
    some ⟨0, PropositionalRules.orElimType⟩ := rfl

theorem existsElim_lookup : (FiniteCertificates.environment objects).constants ``Exists.elim =
    some ⟨1, ExistentialRules.existsElimType⟩ := rfl

theorem orElim_native_header : orElim.toVConstant = (nativeConstant% Or.elim) := rfl

theorem existsElim_native_header : existsElim.toVConstant = (nativeConstant% Exists.elim) := rfl

theorem extends_arithmetic : FiniteCertificates.environment NatLtDefinition.objects ≤
    FiniteCertificates.environment objects :=
  VEnv.LE.trans LogicalAdmission.extends_arithmetic
    (VEnv.LE.trans LogicalDefinitions.history.monotone history.monotone)

theorem sentence_typed (φ : FFL.FirstOrder.ArithmeticSentence) :
    (FiniteCertificates.environment objects).HasType 0 [] (LeanSyntax.formula φ) (.sort .zero) :=
  arithmetic_signature.sentence_typed φ

theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) :=
  NatOrderProofs.zeroLtOne_of_extension extends_arithmetic

/-- Supply constructive lookups to any extension with the native Classical.em
header and the checked Not equation. ClassicalBase constructs such an extension. -/
theorem logic_of_extension {env : VEnv}
    (extension : FiniteCertificates.environment objects ≤ env)
    (excludedMiddle : env.constants ``Classical.em = some ⟨0, PropositionalRules.excludedMiddleType⟩)
    (negationDefinition : env.defeqs PropositionalRules.negationEquation) :
    PropositionalRules.Signature env :=
  ⟨extension.constants rfl, extension.constants rfl, extension.constants rfl,
    extension.constants rfl, extension.constants rfl, extension.constants rfl,
    extension.constants rfl, extension.constants rfl, excludedMiddle,
    extension.constants rfl, extension.constants rfl, negationDefinition⟩

theorem existsIntro_lookup : (FiniteCertificates.environment objects).constants ``Exists.intro =
    some ⟨1, ExistentialRules.existsIntroType⟩ := rfl

theorem equalityTransport_lookup : (FiniteCertificates.environment objects).constants ``Eq.ndrec =
    some ⟨2, EqualityRules.eqNdrecType⟩ := rfl

theorem reflexivity_lookup : (FiniteCertificates.environment objects).constants ``Eq.refl =
    some ⟨1, EqualityRules.eqReflType⟩ := rfl

end VibeMath.Research.LogicalEliminators
