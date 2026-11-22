import Research.EqualityRules
import Research.EqualityCongruence
import Research.ImplicationTranslation
import Research.UniversalClosure
import Foundation.FirstOrder.Syntax.Classical.Eq

/-! Derive Foundation's equality axioms from the standard equality eliminator. -/

open FFL FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.EqualityAxioms

open LeanSyntax LeanTyping LeanTyping.Signature PropositionalRules ContextualLogic
open QuantifiedLogic ImplicationTranslation EqualityRules ExistentialRules

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (S : PropositionalRules.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    (reflType : env.constants ``Eq.refl = some ⟨1, eqReflType⟩)

include A reflType in
theorem refl_axiom : Derives env [] (formula (Theory.Eq.refl ℒₒᵣ)) := by
  exact all_intro A (reflexivity A reflType (.bvar .zero))

include ordered A S introType ndrec reflType in
theorem symm_axiom : Derives env [] (formula (Theory.Eq.symm ℒₒᵣ)) := by
  let p : Semisentence ℒₒᵣ 2 := .rel .eq ![.bvar 1, .bvar 0]
  let q : Semisentence ℒₒᵣ 2 := .rel .eq ![.bvar 0, .bvar 1]
  have h : Derives env (natContext 2) (arrow (formula p) (formula q)) := by
    apply Derives.imp_intro (A.formula_typed p)
    exact symmetry A ordered ndrec reflType (.bvar (.succ (.succ .zero)))
      (.bvar (.succ .zero)) .hyp
  exact all_intro A (all_intro A (from_native ordered A S introType p q h))

include ordered A S introType ndrec in
theorem trans_axiom : Derives env [] (formula (Theory.Eq.trans ℒₒᵣ)) := by
  let p : Semisentence ℒₒᵣ 3 := .rel .eq ![.bvar 2, .bvar 1]
  let q : Semisentence ℒₒᵣ 3 := .rel .eq ![.bvar 1, .bvar 0]
  let r : Semisentence ℒₒᵣ 3 := .rel .eq ![.bvar 2, .bvar 0]
  have native : Derives env (natContext 3) (arrow (formula p) (arrow (formula q) (formula r))) := by
    apply Derives.imp_intro (A.formula_typed p)
    simp only [lift_arrow]
    apply Derives.imp_intro (type_weak ordered (A.formula_typed q))
    have hp : Derives env ((formula q).lift :: formula p :: natContext 3)
        (natEq (.bvar 4) (.bvar 3)) :=
      (Derives.hyp (env := env) (Γ := natContext 3) (p := formula p)).weak ordered (formula q).lift
    exact transitivity A ordered ndrec (.bvar (.succ (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero))) hp .hyp
  have converted := (arrow_map ordered (A.formula_typed p)
    (ClassicalRules.arrow_typed ordered (A.formula_typed q) (A.formula_typed r))
    (A.formula_typed p) (PropositionalNegation.imp_refl (A.formula_typed p))
    (from_native_internal ordered A S introType q r)).imp_elim native
  exact all_intro A (all_intro A (all_intro A
    (from_native ordered A S introType p (.or (∼q) r) converted)))

/-- The conjunction of the two argument equalities, terminated by truth, used in binary congruence
translation. -/
def pairPremise : Semisentence ℒₒᵣ 4 :=
  .and (.rel .eq ![.bvar 0, .bvar 2])
    (.and (.rel .eq ![.bvar 1, .bvar 3]) .verum)

include A S in
private theorem pair_first {Γ : List VExpr}
    (hp : Derives env Γ (binary ``And (natEq (.bvar 1) (.bvar 3))
      (binary ``And (natEq (.bvar 2) (.bvar 4)) trueExpr)))
    (h₁ : env.HasType 0 Γ (natEq (.bvar 1) (.bvar 3)) propType)
    (h₂ : env.HasType 0 Γ (natEq (.bvar 2) (.bvar 4)) propType)
    (ht : env.HasType 0 Γ trueExpr propType) :
    Derives env Γ (natEq (.bvar 1) (.bvar 3)) :=
  .and_left S h₁ (connective_typed A.and h₂ ht) hp

include A S in
private theorem pair_second {Γ : List VExpr}
    (hp : Derives env Γ (binary ``And (natEq (.bvar 1) (.bvar 3))
      (binary ``And (natEq (.bvar 2) (.bvar 4)) trueExpr)))
    (h₁ : env.HasType 0 Γ (natEq (.bvar 1) (.bvar 3)) propType)
    (h₂ : env.HasType 0 Γ (natEq (.bvar 2) (.bvar 4)) propType)
    (ht : env.HasType 0 Γ trueExpr propType) :
    Derives env Γ (natEq (.bvar 2) (.bvar 4)) :=
  .and_left S h₂ ht (.and_right S h₁ (connective_typed A.and h₂ ht) hp)

/-- Translate the arithmetic language's binary function symbols to `Nat.add` or `Nat.mul`. -/
def nativeFunction : Language.ORing.Func 2 → VExpr
  | .add => .const ``Nat.add []
  | .mul => .const ``Nat.mul []

include A in
private theorem native_function_typed (f : Language.ORing.Func 2) (Γ : List VExpr) :
    env.HasType 0 Γ (nativeFunction f) binaryNat := by
  cases f with
  | add => exact .constDF A.add (by simp) (by simp) rfl .nil
  | mul => exact .constDF A.mul (by simp) (by simp) rfl .nil

include ordered A S introType ndrec reflType in
theorem binary_func_axiom (f : Language.ORing.Func 2) :
    Derives env [] (formula (Theory.Eq.funcExt f)) := by
  let q : Semisentence ℒₒᵣ 4 := .rel .eq
    ![.func f ![.bvar 0, .bvar 1], .func f ![.bvar 2, .bvar 3]]
  have h : Derives env (natContext 4) (arrow (formula pairPremise) (formula q)) := by
    apply Derives.imp_intro (A.formula_typed pairPremise)
    have h₁ := type_weak ordered (extra := formula pairPremise) (A.formula_typed
      (.rel .eq ![.bvar 0, .bvar 2] : Semisentence ℒₒᵣ 4))
    have h₂ := type_weak ordered (extra := formula pairPremise) (A.formula_typed
      (.rel .eq ![.bvar 1, .bvar 3] : Semisentence ℒₒᵣ 4))
    have ht := type_weak ordered (extra := formula pairPremise) (A.formula_typed (.verum : Semisentence ℒₒᵣ 4))
    have hfirst := pair_first A S (show Derives env (formula pairPremise :: natContext 4)
      (binary ``And (natEq (.bvar 1) (.bvar 3))
        (binary ``And (natEq (.bvar 2) (.bvar 4)) trueExpr)) from .hyp) h₁ h₂ ht
    have hsecond := pair_second A S (show Derives env (formula pairPremise :: natContext 4)
      (binary ``And (natEq (.bvar 1) (.bvar 3))
        (binary ``And (natEq (.bvar 2) (.bvar 4)) trueExpr)) from .hyp) h₁ h₂ ht
    have hc := EqualityCongruence.binary_congruence ordered A ndrec reflType
      (native_function_typed A f (formula pairPremise :: natContext 4))
      (show env.HasType 0 (formula pairPremise :: natContext 4) (.bvar 1) natType from .bvar (.succ .zero))
      (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ (.succ .zero)))
      (.bvar (.succ (.succ (.succ (.succ .zero))))) hfirst hsecond
    cases f <;> exact hc
  have hclosed := all_intro A (all_intro A (all_intro A (all_intro A
    (from_native ordered A S introType pairPremise q h))))
  cases f <;> exact hclosed

include ordered A S introType ndrec reflType in
theorem func_axiom {k : Nat} (f : Language.ORing.Func k) :
    Derives env [] (formula (Theory.Eq.funcExt f)) := by
  cases f with
  | zero =>
    apply from_native ordered A S introType
      (.verum : Semisentence ℒₒᵣ 0) (.rel .eq ![.func .zero ![], .func .zero ![]])
    apply Derives.imp_intro (A.formula_typed .verum)
    exact reflexivity A reflType (InductionAxiom.zero_typed A)
  | one =>
    apply from_native ordered A S introType
      (.verum : Semisentence ℒₒᵣ 0) (.rel .eq ![.func .one ![], .func .one ![]])
    apply Derives.imp_intro (A.formula_typed .verum)
    exact reflexivity A reflType (InductionAxiom.succ_typed A (InductionAxiom.zero_typed A))
  | add => exact binary_func_axiom ordered A S introType ndrec reflType .add
  | mul => exact binary_func_axiom ordered A S introType ndrec reflType .mul

/-- Translate equality or strict order to the corresponding binary predicate on natural numbers. -/
def nativeRelation : Language.ORing.Rel 2 → VExpr
  | .eq => .app (.const ``Eq [.succ .zero]) natType
  | .lt => .const ``Nat.lt []

include A in
private theorem native_relation_typed (r : Language.ORing.Rel 2) (Γ : List VExpr) :
    env.HasType 0 Γ (nativeRelation r) binaryRelation := by
  cases r with
  | lt => exact .constDF A.lt (by simp) (by simp) rfl .nil
  | eq =>
    have hc : env.HasType 0 Γ (.const ``Eq [.succ .zero])
        (eqType.instL [.succ .zero]) :=
      .constDF A.eq (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
    simpa [VEnv.HasType, eqType, binaryRelation, nativeRelation, natType, propType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN] using
      VEnv.IsDefEq.appDF hc (A.nat_typed Γ)

include ordered A S introType ndrec in
theorem binary_rel_axiom (r : Language.ORing.Rel 2) :
    Derives env [] (formula (Theory.Eq.relExt r)) := by
  let q : Semisentence ℒₒᵣ 4 := .rel r ![.bvar 0, .bvar 1]
  let t : Semisentence ℒₒᵣ 4 := .rel r ![.bvar 2, .bvar 3]
  have h : Derives env (natContext 4)
      (arrow (formula pairPremise) (arrow (formula q) (formula t))) := by
    apply Derives.imp_intro (A.formula_typed pairPremise)
    simp only [lift_arrow]
    have h₁ := type_weak ordered (extra := formula pairPremise) (A.formula_typed
      (.rel .eq ![.bvar 0, .bvar 2] : Semisentence ℒₒᵣ 4))
    have h₂ := type_weak ordered (extra := formula pairPremise) (A.formula_typed
      (.rel .eq ![.bvar 1, .bvar 3] : Semisentence ℒₒᵣ 4))
    have ht := type_weak ordered (extra := formula pairPremise) (A.formula_typed (.verum : Semisentence ℒₒᵣ 4))
    have hfirst := pair_first A S (show Derives env (formula pairPremise :: natContext 4)
      (binary ``And (natEq (.bvar 1) (.bvar 3))
        (binary ``And (natEq (.bvar 2) (.bvar 4)) trueExpr)) from .hyp) h₁ h₂ ht
    have hsecond := pair_second A S (show Derives env (formula pairPremise :: natContext 4)
      (binary ``And (natEq (.bvar 1) (.bvar 3))
        (binary ``And (natEq (.bvar 2) (.bvar 4)) trueExpr)) from .hyp) h₁ h₂ ht
    apply Derives.imp_intro (type_weak ordered (A.formula_typed q))
    have hfirst' : Derives env ((formula q).lift :: formula pairPremise :: natContext 4)
        (natEq (.bvar 2) (.bvar 4)) := hfirst.weak ordered (formula q).lift
    have hsecond' : Derives env ((formula q).lift :: formula pairPremise :: natContext 4)
        (natEq (.bvar 3) (.bvar 5)) := hsecond.weak ordered (formula q).lift
    have hmajor : Derives env ((formula q).lift :: formula pairPremise :: natContext 4)
        (.app (.app (nativeRelation r) (.bvar 2)) (.bvar 3)) := by
      cases r <;> exact .hyp
    have hc := EqualityCongruence.relation_congruence ordered A ndrec
      (native_relation_typed A r ((formula q).lift :: formula pairPremise :: natContext 4))
      (show env.HasType 0 ((formula q).lift :: formula pairPremise :: natContext 4)
        (.bvar 2) natType from .bvar (.succ (.succ .zero)))
      (.bvar (.succ (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ (.succ .zero))))
      (.bvar (.succ (.succ (.succ (.succ (.succ .zero)))))) hfirst' hsecond' hmajor
    cases r <;> exact hc
  have converted := (arrow_map ordered (A.formula_typed pairPremise)
    (ClassicalRules.arrow_typed ordered (A.formula_typed q) (A.formula_typed t))
    (A.formula_typed pairPremise) (PropositionalNegation.imp_refl (A.formula_typed pairPremise))
    (from_native_internal ordered A S introType q t)).imp_elim h
  have hclosed := all_intro A (all_intro A (all_intro A (all_intro A
    (from_native ordered A S introType pairPremise (.or (∼q) t) converted))))
  cases r <;> exact hclosed

include ordered A S introType ndrec in
theorem rel_axiom {k : Nat} (r : Language.ORing.Rel k) :
    Derives env [] (formula (Theory.Eq.relExt r)) := by
  cases r with
  | eq => exact binary_rel_axiom ordered A S introType ndrec .eq
  | lt => exact binary_rel_axiom ordered A S introType ndrec .lt

include ordered A S introType ndrec reflType in
/-- All equality axioms of the arithmetic language, including symbol congruence. -/
theorem proves_equality (φ : ArithmeticSentence) (h : φ ∈ Theory.eqAxiom ℒₒᵣ) :
    Derives env [] (formula φ) := by
  cases h with
  | refl => exact refl_axiom A reflType
  | symm => exact symm_axiom ordered A S introType ndrec reflType
  | trans => exact trans_axiom ordered A S introType ndrec
  | funcExt f => exact func_axiom ordered A S introType ndrec reflType f
  | relExt r => exact rel_axiom ordered A S introType ndrec r

end VibeMath.Research.EqualityAxioms
