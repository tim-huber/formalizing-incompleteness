import Research.LeanTyping

/-!
# Propositional proof constructors in the actual core judgment

Each logical rule below is derived from the exact type of a standard Lean
constant. All expressions and proof terms can have an arbitrary ambient
context; lifting prevents the rule's extra binders from capturing parameters.
The finite signature is still to be proved for the selected target environment.
-/

open Lean4Lean

namespace VibeMath.Research.PropositionalRules

open LeanSyntax LeanTyping

/-- Nondependent implication, lifting the conclusion beneath the premise binder. -/
def arrow (p q : VExpr) : VExpr := .forallE p q.lift

/-- The core header for building a conjunction from proofs of its two propositions. -/
def andIntroType : VExpr :=
  .forallE propType (.forallE propType
    (.forallE (.bvar 1) (.forallE (.bvar 1) (binary ``And (.bvar 3) (.bvar 2)))))

/-- The core header extracting the left conjunct. -/
def andLeftType : VExpr :=
  .forallE propType (.forallE propType
    (.forallE (binary ``And (.bvar 1) (.bvar 0)) (.bvar 2)))

/-- The core header extracting the right conjunct. -/
def andRightType : VExpr :=
  .forallE propType (.forallE propType
    (.forallE (binary ``And (.bvar 1) (.bvar 0)) (.bvar 1)))

/-- The core header injecting a proof into the left disjunct. -/
def orLeftType : VExpr :=
  .forallE propType (.forallE propType
    (.forallE (.bvar 1) (binary ``Or (.bvar 2) (.bvar 1))))

/-- The core header injecting a proof into the right disjunct. -/
def orRightType : VExpr :=
  .forallE propType (.forallE propType
    (.forallE (.bvar 0) (binary ``Or (.bvar 2) (.bvar 1))))

/-- The core disjunction-elimination header with a proposition-valued conclusion and two implication
branches. -/
def orElimType : VExpr :=
  .forallE propType (.forallE propType (.forallE propType
    (.forallE (binary ``Or (.bvar 2) (.bvar 1))
      (.forallE (arrow (.bvar 3) (.bvar 1))
        (.forallE (arrow (.bvar 3) (.bvar 2)) (.bvar 3))))))

/-- The universe-polymorphic header eliminating falsehood into an arbitrary sort. -/
def falseElimType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE falseExpr (.bvar 1))

/-- The core type `Prop → Prop` of the named negation connective. -/
def negationType : VExpr := .forallE propType propType

/-- The defining equation identifying the named `Not` constant with implication to falsehood. -/
def negationEquation : VDefEq :=
  ⟨0, .const ``Not [], .lam propType (notExpr (.bvar 0)), negationType⟩

/-- The header `∀ p : Prop, p ∨ Not p`, using the named negation constant. -/
def excludedMiddleType : VExpr :=
  .forallE propType (binary ``Or (.bvar 0) (.app (.const ``Not []) (.bvar 0)))

/-- Exact headers and the negation equation needed to construct proofs with the propositional
connectives and excluded middle. -/
structure Signature (env : VEnv) : Prop where
  truth : env.constants ``True.intro = some ⟨0, trueExpr⟩
  falseElim : env.constants ``False.elim = some ⟨1, falseElimType⟩
  andIntro : env.constants ``And.intro = some ⟨0, andIntroType⟩
  andLeft : env.constants ``And.left = some ⟨0, andLeftType⟩
  andRight : env.constants ``And.right = some ⟨0, andRightType⟩
  orLeft : env.constants ``Or.inl = some ⟨0, orLeftType⟩
  orRight : env.constants ``Or.inr = some ⟨0, orRightType⟩
  orElim : env.constants ``Or.elim = some ⟨0, orElimType⟩
  excludedMiddle : env.constants ``Classical.em = some ⟨0, excludedMiddleType⟩
  falsum : env.constants ``False = some ⟨0, propType⟩
  orConst : env.constants ``Or = some ⟨0, binaryConnective⟩
  negationDefinition : env.defeqs negationEquation

/-- Apply a universe-monomorphic logical constant to two proposition arguments. -/
def app₂ (name : Lean.Name) (p q : VExpr) : VExpr :=
  .app (.app (.const name []) p) q

private theorem constant {env : VEnv} {Γ : List VExpr} {name : Lean.Name} {ty : VExpr}
    (h : env.constants name = some ⟨0, ty⟩) :
    env.HasType 0 Γ (.const name []) (ty.instL []) :=
  .constDF h (by simp) (by simp) rfl .nil

theorem implication_elim {env : VEnv} {Γ : List VExpr} {p q f a : VExpr}
    (hf : env.HasType 0 Γ f (arrow p q)) (ha : env.HasType 0 Γ a p) :
    env.HasType 0 Γ (.app f a) q := by
  have h := VEnv.IsDefEq.appDF hf ha
  simpa only [VEnv.HasType, VExpr.inst_lift] using h

theorem implication_intro {env : VEnv} {Γ : List VExpr} {p q proof : VExpr}
    (hp : env.HasType 0 Γ p propType)
    (h : env.HasType 0 (p :: Γ) proof q.lift) :
    env.HasType 0 Γ (.lam p proof) (arrow p q) := .lamDF hp h

namespace Signature

variable {env : VEnv} (S : Signature env) {Γ : List VExpr}

include S in
theorem truth_intro : env.HasType 0 Γ (.const ``True.intro []) trueExpr := constant S.truth

include S in
theorem falsity_elim {p proof : VExpr}
    (hp : env.HasType 0 Γ p propType) (h : env.HasType 0 Γ proof falseExpr) :
    env.HasType 0 Γ (.app (.app (.const ``False.elim [.zero]) p) proof) p := by
  have hc : env.HasType 0 Γ (.const ``False.elim [.zero]) (falseElimType.instL [.zero]) :=
    .constDF S.falseElim (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have h₁ := VEnv.IsDefEq.appDF hc hp
  have h₁' : env.HasType 0 Γ (.app (.const ``False.elim [.zero]) p) (arrow falseExpr p) := by
    simpa [VEnv.HasType, falseElimType, propType, arrow, falseExpr,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar] using h₁
  exact implication_elim h₁' h

include S in
theorem and_intro {p q a b : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (ha : env.HasType 0 Γ a p) (hb : env.HasType 0 Γ b q) :
    env.HasType 0 Γ (.app (.app (app₂ ``And.intro p q) a) b) (binary ``And p q) := by
  have h₁ := VEnv.IsDefEq.appDF (constant (Γ := Γ) S.andIntro) hp
  have h₂ := VEnv.IsDefEq.appDF h₁ hq
  have h₂' : env.HasType 0 Γ (app₂ ``And.intro p q)
      (arrow p (arrow q (binary ``And p q))) := by
    simpa [VEnv.HasType, andIntroType, propType, arrow, binary, app₂,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN,
      VExpr.inst_liftN_lo, VExpr.liftN'_liftN_lo] using h₂
  exact implication_elim (implication_elim h₂' ha) hb

include S in
theorem and_left {p q proof : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : env.HasType 0 Γ proof (binary ``And p q)) :
    env.HasType 0 Γ (.app (app₂ ``And.left p q) proof) p := by
  have h₂ := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (constant (Γ := Γ) S.andLeft) hp) hq
  have h₂' : env.HasType 0 Γ (app₂ ``And.left p q) (arrow (binary ``And p q) p) := by
    simpa [VEnv.HasType, andLeftType, propType, arrow, binary, app₂,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.inst_liftN_lo] using h₂
  exact implication_elim h₂' h

include S in
theorem and_right {p q proof : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : env.HasType 0 Γ proof (binary ``And p q)) :
    env.HasType 0 Γ (.app (app₂ ``And.right p q) proof) q := by
  have h₂ := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (constant (Γ := Γ) S.andRight) hp) hq
  have h₂' : env.HasType 0 Γ (app₂ ``And.right p q) (arrow (binary ``And p q) q) := by
    simpa [VEnv.HasType, andRightType, propType, arrow, binary, app₂,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.inst_liftN_lo] using h₂
  exact implication_elim h₂' h

include S in
theorem or_left {p q proof : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : env.HasType 0 Γ proof p) :
    env.HasType 0 Γ (.app (app₂ ``Or.inl p q) proof) (binary ``Or p q) := by
  have h₂ := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (constant (Γ := Γ) S.orLeft) hp) hq
  have h₂' : env.HasType 0 Γ (app₂ ``Or.inl p q) (arrow p (binary ``Or p q)) := by
    simpa [VEnv.HasType, orLeftType, propType, arrow, binary, app₂,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN,
      VExpr.inst_liftN_lo] using h₂
  exact implication_elim h₂' h

include S in
theorem or_right {p q proof : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (h : env.HasType 0 Γ proof q) :
    env.HasType 0 Γ (.app (app₂ ``Or.inr p q) proof) (binary ``Or p q) := by
  have h₂ := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (constant (Γ := Γ) S.orRight) hp) hq
  have h₂' : env.HasType 0 Γ (app₂ ``Or.inr p q) (arrow q (binary ``Or p q)) := by
    simpa [VEnv.HasType, orRightType, propType, arrow, binary, app₂,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN,
      VExpr.inst_liftN_lo] using h₂
  exact implication_elim h₂' h

include S in
theorem or_elim {p q r major left right : VExpr}
    (hp : env.HasType 0 Γ p propType) (hq : env.HasType 0 Γ q propType)
    (hr : env.HasType 0 Γ r propType)
    (hm : env.HasType 0 Γ major (binary ``Or p q))
    (hl : env.HasType 0 Γ left (arrow p r)) (hrr : env.HasType 0 Γ right (arrow q r)) :
    env.HasType 0 Γ (.app (.app (.app (.app (app₂ ``Or.elim p q) r) major) left) right) r := by
  have h₂ := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (constant (Γ := Γ) S.orElim) hp) hq
  have h₃ := VEnv.IsDefEq.appDF h₂ hr
  have h₃' : env.HasType 0 Γ (.app (app₂ ``Or.elim p q) r)
      (arrow (binary ``Or p q) (arrow (arrow p r) (arrow (arrow q r) r))) := by
    simpa [VEnv.HasType, orElimType, propType, arrow, binary, app₂,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN,
      VExpr.inst_liftN_lo, VExpr.inst_liftN', VExpr.liftN'_liftN_lo, liftVar] using h₃
  exact implication_elim (implication_elim (implication_elim h₃' hm) hl) hrr

include S in
theorem negation_unfold {p : VExpr} (hp : env.HasType 0 Γ p propType) :
    env.IsDefEq 0 Γ (.app (.const ``Not []) p) (notExpr p) propType := by
  have hn : env.IsDefEq 0 Γ (.const ``Not []) (.lam propType (notExpr (.bvar 0))) negationType :=
    .extra S.negationDefinition (ls := []) (by simp) rfl
  have hf : env.HasType 0 (.bvar 0 :: propType :: Γ) falseExpr propType := constant S.falsum
  have hb : env.HasType 0 (propType :: Γ) (notExpr (.bvar 0)) propType := by
    have hs : env.IsDefEq 0 (propType :: Γ) (.sort (.imax .zero .zero)) propType
        (.sort (.succ (.imax .zero .zero))) :=
      .sortDF ⟨trivial, trivial⟩ trivial VLevel.imax_zero
    exact .defeqDF hs (.forallEDF (.bvar .zero) hf)
  have out := (VEnv.IsDefEq.appDF hn hp).trans (VEnv.IsDefEq.beta hb hp)
  simpa [notExpr, falseExpr, propType, VExpr.inst, VExpr.instVar] using out

include S in
theorem excluded_middle {p : VExpr} (hp : env.HasType 0 Γ p propType) :
    env.HasType 0 Γ (.app (.const ``Classical.em []) p) (binary ``Or p (notExpr p)) := by
  have raw : env.HasType 0 Γ (.app (.const ``Classical.em []) p)
      (binary ``Or p (.app (.const ``Not []) p)) := by
    simpa [VEnv.HasType, excludedMiddleType, propType, binary,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar] using
      VEnv.IsDefEq.appDF (constant (Γ := Γ) S.excludedMiddle) hp
  have hor : env.HasType 0 Γ (.app (.const ``Or []) p) (.forallE propType propType) :=
    VEnv.IsDefEq.appDF (constant S.orConst) hp
  exact .defeqDF (VEnv.IsDefEq.appDF hor (S.negation_unfold hp)) raw

end Signature

#print axioms Signature.or_elim
#print axioms Signature.excluded_middle

end VibeMath.Research.PropositionalRules
