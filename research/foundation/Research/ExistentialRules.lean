import Research.Substitution
import Research.LeanTyping

/-!
# Existential proof rules in Lean4Lean

The constructor type is recorded exactly, including its universe parameter.
The proof rule is derived by applying that constructor, with substitutions
tracked through all its binders. Arithmetic formulas may have arbitrary outer
number parameters: no closedness assumption is imposed on the predicate.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.ExistentialRules

open LeanSyntax LeanTyping LeanTyping.Signature

/-- Existential quantification over natural numbers in core syntax. -/
def existsApp (predicate : VExpr) : VExpr :=
  .app (.app (.const ``Exists [.succ .zero]) natType) predicate

/-- The universe-polymorphic header introducing an existential from a witness and its predicate
proof. -/
def existsIntroType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) propType)
      (.forallE (.bvar 1)
        (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.app (.const ``Exists [.param 0]) (.bvar 3)) (.bvar 2)))))

/-- Construct an existential proof over natural numbers from the explicit witness and proof term. -/
def existsIntroTerm (predicate witness proof : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``Exists.intro [.succ .zero]) natType)
    predicate) witness) proof

/-- The native header retains the eta-expanded predicate `fun x => p x`. -/
def existsElimType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) propType)
      (.forallE propType
        (.forallE (.app (.app (.const ``Exists [.param 0]) (.bvar 2))
          (.lam (.bvar 2) (.app (.bvar 2) (.bvar 0))))
          (.forallE
            (.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0)) (.bvar 3)))
            (.bvar 2)))))

/-- The type of an existential-elimination branch: a natural-number witness and its predicate proof
imply the lifted conclusion. -/
def branchType (predicate conclusion : VExpr) : VExpr :=
  .forallE natType (.forallE (.app predicate.lift (.bvar 0)) (conclusion.liftN 2))

/-- Apply existential elimination over natural numbers to a major premise and a branch proof. -/
def existsElimTerm (predicate conclusion major branch : VExpr) : VExpr :=
  .app (.app (.app (.app (.app (.const ``Exists.elim [.succ .zero]) natType)
    predicate) conclusion) major) branch

theorem exists_intro_core {env : VEnv} (S : Signature env)
    (constructorType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    {Γ : List VExpr} {predicate witness proof : VExpr}
    (hp : env.HasType 0 Γ predicate (.forallE natType propType))
    (hw : env.HasType 0 Γ witness natType)
    (hproof : env.HasType 0 Γ proof (.app predicate witness)) :
    env.HasType 0 Γ (existsIntroTerm predicate witness proof) (existsApp predicate) := by
  have hc : env.HasType 0 Γ (.const ``Exists.intro [.succ .zero])
      (existsIntroType.instL [.succ .zero]) :=
    .constDF constructorType (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have h₁ := VEnv.IsDefEq.appDF hc (S.nat_typed Γ)
  have h₁' : env.HasType 0 Γ (.app (.const ``Exists.intro [.succ .zero]) natType)
      (.forallE (.forallE natType propType)
        (.forallE natType (.forallE (.app (.bvar 1) (.bvar 0)) (existsApp (.bvar 2))))) := by
    simpa [VEnv.HasType, existsIntroType, existsApp, natType, propType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN] using h₁
  have h₂ := VEnv.IsDefEq.appDF h₁' hp
  have h₂' : env.HasType 0 Γ
      (.app (.app (.const ``Exists.intro [.succ .zero]) natType) predicate)
      (.forallE natType (.forallE (.app predicate.lift (.bvar 0))
        (existsApp (predicate.liftN 2)))) := by
    simpa [VEnv.HasType, existsApp, natType, propType, VExpr.inst, VExpr.instVar] using h₂
  have h₃ := VEnv.IsDefEq.appDF h₂' hw
  have h₃' : env.HasType 0 Γ
      (.app (.app (.app (.const ``Exists.intro [.succ .zero]) natType) predicate) witness)
      (.forallE (.app predicate witness) ((existsApp predicate).lift)) := by
    simpa [VEnv.HasType, existsApp, natType, VExpr.inst, VExpr.instVar,
      VExpr.inst_lift, VExpr.inst_liftN_lo, VExpr.liftN] using h₃
  have h₄ := VEnv.IsDefEq.appDF h₃' hproof
  simpa only [VEnv.HasType, existsIntroTerm, VExpr.inst_lift] using h₄

theorem exists_intro {env : VEnv} (S : Signature env)
    (constructorType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) (t : Semiterm ℒₒᵣ Empty n)
    {proof : VExpr}
    (hproof : env.HasType 0 (natContext n) proof (formula (instantiate p t))) :
    env.HasType 0 (natContext n)
      (existsIntroTerm (.lam natType (formula p)) (term t) proof)
      (formula (.exs p)) := by
  have heq : env.IsDefEq 0 (natContext n)
      (.app (.lam natType (formula p)) (term t))
      (formula (instantiate p t)) propType := by
    rw [formula_instantiate]
    exact .beta (S.formula_typed p) (S.term_typed t)
  exact exists_intro_core S constructorType
    (.lamDF (S.nat_typed _) (S.formula_typed p)) (S.term_typed t)
    (.defeqDF (.symm heq) hproof)

/-- Eliminate an existential using a branch valid for an arbitrary witness.
The conclusion is lifted across both the witness and its proof binder. -/
theorem exists_elim_core {env : VEnv} (S : Signature env)
    (eliminatorType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    {Γ : List VExpr} {predicate conclusion major branch : VExpr}
    (hp : env.HasType 0 Γ predicate (.forallE natType propType))
    (hq : env.HasType 0 Γ conclusion propType)
    (hmajor : env.HasType 0 Γ major (existsApp predicate))
    (hbranch : env.HasType 0 Γ branch (branchType predicate conclusion)) :
    env.HasType 0 Γ (existsElimTerm predicate conclusion major branch) conclusion := by
  have hc : env.HasType 0 Γ (.const ``Exists.elim [.succ .zero])
      (existsElimType.instL [.succ .zero]) :=
    .constDF eliminatorType (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have h₁ := VEnv.IsDefEq.appDF hc (S.nat_typed Γ)
  have h₂ := VEnv.IsDefEq.appDF h₁ hp
  have h₃ := VEnv.IsDefEq.appDF h₂ hq
  have h₃' : env.HasType 0 Γ
      (.app (.app (.app (.const ``Exists.elim [.succ .zero]) natType) predicate) conclusion)
      (.forallE (existsApp (.lam natType (.app predicate.lift (.bvar 0))))
        (.forallE ((branchType predicate conclusion).lift) (conclusion.liftN 2))) := by
    simpa [VEnv.HasType, existsElimType, existsApp, branchType, natType, propType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN,
      VExpr.inst_liftN_lo, VExpr.inst_liftN', VExpr.inst_lift,
      VExpr.liftN_liftN, VExpr.liftN'_liftN_lo, liftVar] using h₃
  have hex : env.HasType 0 Γ (.app (.const ``Exists [.succ .zero]) natType)
      (.forallE (.forallE natType propType) propType) := by
    have h := VEnv.IsDefEq.appDF
      (VEnv.IsDefEq.constDF S.existsConst (by simp [VLevel.WF])
        (by simp [VLevel.WF]) rfl (.cons rfl .nil)) (S.nat_typed Γ)
    simpa [VEnv.HasType, existsType, natType, propType, VExpr.instL, VLevel.inst,
      VExpr.inst, VExpr.instVar] using h
  have hη : env.IsDefEq 0 Γ
      (existsApp (.lam natType (.app predicate.lift (.bvar 0)))) (existsApp predicate) propType :=
    VEnv.IsDefEq.appDF hex (VEnv.IsDefEq.eta hp)
  have h₄ := VEnv.IsDefEq.appDF h₃' (VEnv.IsDefEq.defeqDF hη.symm hmajor)
  have h₄' : env.HasType 0 Γ
      (.app (.app (.app (.app (.const ``Exists.elim [.succ .zero]) natType)
        predicate) conclusion) major)
      (.forallE (branchType predicate conclusion) conclusion.lift) := by
    simpa [VEnv.HasType, VExpr.inst, VExpr.inst_lift, VExpr.inst_liftN_lo] using h₄
  have h₅ := VEnv.IsDefEq.appDF h₄' hbranch
  simpa only [VEnv.HasType, existsElimTerm, VExpr.inst_lift] using h₅

theorem exists_elim {env : VEnv} (S : Signature env)
    (eliminatorType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    {n : Nat} (p : Semisentence ℒₒᵣ (n + 1)) (q : Semisentence ℒₒᵣ n)
    {major branch : VExpr}
    (hmajor : env.HasType 0 (natContext n) major (formula (.exs p)))
    (hbranch : env.HasType 0 (natContext n) branch
      (branchType (.lam natType (formula p)) (formula q))) :
    env.HasType 0 (natContext n)
      (existsElimTerm (.lam natType (formula p)) (formula q) major branch) (formula q) :=
  exists_elim_core S eliminatorType
    (.lamDF (S.nat_typed _) (S.formula_typed p)) (S.formula_typed q) hmajor hbranch

#print axioms exists_intro
#print axioms exists_elim

end VibeMath.Research.ExistentialRules
