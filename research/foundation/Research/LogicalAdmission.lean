import Research.NatLtDefinition

/-!
Concrete native logical inductives needed by the arithmetic translation.
Their headers and constructor computation equations preserve core ordering.
These packages do not yet implement general safe inductive admission.
-/

open Lean4Lean

namespace VibeMath.Research.LogicalAdmission

open NativeDeclarationData VEnv

/-- The universe count and core type of native `Eq`, used for exact signature comparison. -/
def eqConstant : VConstant := nativeConstant% Eq
/-- The universe count and core type of native `Eq.refl`, used for exact signature comparison. -/
def eqReflConstant : VConstant := nativeConstant% Eq.refl
/-- The universe count and core type of native `Eq.rec`, used for exact signature comparison. -/
def eqRecConstant : VConstant := nativeConstant% Eq.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def eqEquation : VDefEq :=
  vdefeq((α : Sort u) (a : α) (motive : (b : α) → a = b → Sort v)
    (r : motive a (Eq.refl a)) => @Eq.rec.{v, u} α a motive r a (Eq.refl a) ≡ r)

/-- Insert the exact headers for `Eq`, `Eq.refl`, `Eq.rec`, then the displayed computation equations
if any. An occupied constant name causes failure. -/
def addEq (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Eq eqConstant
  let env ← env.addConst ``Eq.refl eqReflConstant
  let env ← env.addConst ``Eq.rec eqRecConstant
  return (env.addDefEq eqEquation)

theorem eq_ordered {env env' : VEnv} (henv : env.Ordered) :
    addEq env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact (.defeq henv ⟨by type_tac, by type_tac⟩)

theorem eq_monotone {env env' : VEnv} (h : addEq env = some env') : env ≤ env' := by
  unfold addEq at h
  obtain ⟨e0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (VEnv.LE.trans (VEnv.addConst_le h0) (VEnv.LE.trans (VEnv.addConst_le h1) (VEnv.LE.trans (VEnv.addConst_le h2) VEnv.addDefEq_le)))

/-- Extend `NatLtDefinition.objects` with `Eq.rec`, `Eq.refl`, `Eq` and the computation equations
listed here, in lookup order. -/
def eqObjects : List VObject :=
  [.defeq eqEquation,
    .const ``Eq.rec eqRecConstant,
    .const ``Eq.refl eqReflConstant,
    .const ``Eq eqConstant] ++ NatLtDefinition.objects

theorem addEq_base : addEq (FiniteCertificates.environment NatLtDefinition.objects) =
    some (FiniteCertificates.environment eqObjects) := by
  unfold addEq
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem eq_base_ordered : (FiniteCertificates.environment eqObjects).Ordered :=
  eq_ordered NatLtDefinition.base_ordered addEq_base

/-- The universe count and core type of native `True`, used for exact signature comparison. -/
def trueConstant : VConstant := nativeConstant% True
/-- The universe count and core type of native `True.intro`, used for exact signature comparison. -/
def trueIntroConstant : VConstant := nativeConstant% True.intro
/-- The universe count and core type of native `True.rec`, used for exact signature comparison. -/
def trueRecConstant : VConstant := nativeConstant% True.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def trueEquation : VDefEq :=
  vdefeq((motive : True → Sort u) (r : motive True.intro) =>
    @True.rec.{u} motive r True.intro ≡ r)

/-- Insert the exact headers for `True`, `True.intro`, `True.rec`, then the displayed computation
equations if any. An occupied constant name causes failure. -/
def addTrue (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``True trueConstant
  let env ← env.addConst ``True.intro trueIntroConstant
  let env ← env.addConst ``True.rec trueRecConstant
  return (env.addDefEq trueEquation)

theorem true_ordered {env env' : VEnv} (henv : env.Ordered) :
    addTrue env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact (.defeq henv ⟨by type_tac, by type_tac⟩)

theorem true_monotone {env env' : VEnv} (h : addTrue env = some env') : env ≤ env' := by
  unfold addTrue at h
  obtain ⟨e0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (VEnv.LE.trans (VEnv.addConst_le h0) (VEnv.LE.trans (VEnv.addConst_le h1) (VEnv.LE.trans (VEnv.addConst_le h2) VEnv.addDefEq_le)))

/-- Extend `eqObjects` with `True.rec`, `True.intro`, `True` and the computation equations listed
here, in lookup order. -/
def trueObjects : List VObject :=
  [.defeq trueEquation,
    .const ``True.rec trueRecConstant,
    .const ``True.intro trueIntroConstant,
    .const ``True trueConstant] ++ eqObjects

theorem addTrue_base : addTrue (FiniteCertificates.environment eqObjects) =
    some (FiniteCertificates.environment trueObjects) := by
  unfold addTrue
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem true_base_ordered : (FiniteCertificates.environment trueObjects).Ordered :=
  true_ordered eq_base_ordered addTrue_base

/-- The universe count and core type of native `False`, used for exact signature comparison. -/
def falseConstant : VConstant := nativeConstant% False
/-- The universe count and core type of native `False.rec`, used for exact signature comparison. -/
def falseRecConstant : VConstant := nativeConstant% False.rec

/-- Insert the exact headers for `False`, `False.rec`, then the displayed computation equations if
any. An occupied constant name causes failure. -/
def addFalse (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``False falseConstant
  let env ← env.addConst ``False.rec falseRecConstant
  return env

theorem false_ordered {env env' : VEnv} (henv : env.Ordered) :
    addFalse env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨hfalse, _⟩ added
  exact .const henv ⟨_, by type_tac⟩ added

theorem false_monotone {env env' : VEnv} (h : addFalse env = some env') : env ≤ env' := by
  unfold addFalse at h
  obtain ⟨e0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  exact (VEnv.LE.trans (VEnv.addConst_le h0) (VEnv.addConst_le h))

/-- Extend `trueObjects` with `False.rec`, `False` and the computation equations listed here, in
lookup order. -/
def falseObjects : List VObject :=
  [.const ``False.rec falseRecConstant,
    .const ``False falseConstant] ++ trueObjects

theorem addFalse_base : addFalse (FiniteCertificates.environment trueObjects) =
    some (FiniteCertificates.environment falseObjects) := by
  unfold addFalse
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  rfl

theorem false_base_ordered : (FiniteCertificates.environment falseObjects).Ordered :=
  false_ordered true_base_ordered addFalse_base

/-- The universe count and core type of native `And`, used for exact signature comparison. -/
def andConstant : VConstant := nativeConstant% And
/-- The universe count and core type of native `And.intro`, used for exact signature comparison. -/
def andIntroConstant : VConstant := nativeConstant% And.intro
/-- The universe count and core type of native `And.rec`, used for exact signature comparison. -/
def andRecConstant : VConstant := nativeConstant% And.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def andEquation : VDefEq :=
  vdefeq((a b : Prop) (motive : And a b → Sort u)
    (r : (ha : a) → (hb : b) → motive (And.intro ha hb)) (ha : a) (hb : b) =>
    @And.rec.{u} a b motive r (And.intro ha hb) ≡ r ha hb)

/-- Insert the exact headers for `And`, `And.intro`, `And.rec`, then the displayed computation
equations if any. An occupied constant name causes failure. -/
def addAnd (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``And andConstant
  let env ← env.addConst ``And.intro andIntroConstant
  let env ← env.addConst ``And.rec andRecConstant
  return (env.addDefEq andEquation)

theorem and_ordered {env env' : VEnv} (henv : env.Ordered) :
    addAnd env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact (.defeq henv ⟨by type_tac, by type_tac⟩)

theorem and_monotone {env env' : VEnv} (h : addAnd env = some env') : env ≤ env' := by
  unfold addAnd at h
  obtain ⟨e0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (VEnv.LE.trans (VEnv.addConst_le h0) (VEnv.LE.trans (VEnv.addConst_le h1) (VEnv.LE.trans (VEnv.addConst_le h2) VEnv.addDefEq_le)))

/-- Extend `falseObjects` with `And.rec`, `And.intro`, `And` and the computation equations listed
here, in lookup order. -/
def andObjects : List VObject :=
  [.defeq andEquation,
    .const ``And.rec andRecConstant,
    .const ``And.intro andIntroConstant,
    .const ``And andConstant] ++ falseObjects

theorem addAnd_base : addAnd (FiniteCertificates.environment falseObjects) =
    some (FiniteCertificates.environment andObjects) := by
  unfold addAnd
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem and_base_ordered : (FiniteCertificates.environment andObjects).Ordered :=
  and_ordered false_base_ordered addAnd_base

/-- The universe count and core type of native `Or`, used for exact signature comparison. -/
def orConstant : VConstant := nativeConstant% Or
/-- The universe count and core type of native `Or.inl`, used for exact signature comparison. -/
def orLeftConstant : VConstant := nativeConstant% Or.inl
/-- The universe count and core type of native `Or.inr`, used for exact signature comparison. -/
def orRightConstant : VConstant := nativeConstant% Or.inr
/-- The universe count and core type of native `Or.rec`, used for exact signature comparison. -/
def orRecConstant : VConstant := nativeConstant% Or.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def orLeftEquation : VDefEq :=
  vdefeq((a b : Prop) (motive : Or a b → Prop)
    (l : (ha : a) → motive (Or.inl ha)) (r : (hb : b) → motive (Or.inr hb)) (ha : a) =>
    @Or.rec a b motive l r (Or.inl ha) ≡ l ha)

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def orRightEquation : VDefEq :=
  vdefeq((a b : Prop) (motive : Or a b → Prop)
    (l : (ha : a) → motive (Or.inl ha)) (r : (hb : b) → motive (Or.inr hb)) (hb : b) =>
    @Or.rec a b motive l r (Or.inr hb) ≡ r hb)

/-- Insert the exact headers for `Or`, `Or.inl`, `Or.inr`, `Or.rec`, then the displayed computation
equations if any. An occupied constant name causes failure. -/
def addOr (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Or orConstant
  let env ← env.addConst ``Or.inl orLeftConstant
  let env ← env.addConst ``Or.inr orRightConstant
  let env ← env.addConst ``Or.rec orRecConstant
  return ((env.addDefEq orLeftEquation).addDefEq orRightEquation)

theorem or_ordered {env env' : VEnv} (henv : env.Ordered) :
    addOr env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h2, h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h3, h2, h1, h0, _⟩ ⟨⟩
  exact (.defeq (.defeq henv ⟨by type_tac, by type_tac⟩) ⟨by type_tac, by type_tac⟩)

theorem or_monotone {env env' : VEnv} (h : addOr env = some env') : env ≤ env' := by
  unfold addOr at h
  obtain ⟨e0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e3, h3, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (VEnv.LE.trans (VEnv.addConst_le h0) (VEnv.LE.trans (VEnv.addConst_le h1) (VEnv.LE.trans (VEnv.addConst_le h2) (VEnv.LE.trans (VEnv.addConst_le h3) (VEnv.LE.trans VEnv.addDefEq_le VEnv.addDefEq_le)))))

/-- Extend `andObjects` with `Or.rec`, `Or.inr`, `Or.inl`, `Or` and the computation equations listed
here, in lookup order. -/
def orObjects : List VObject :=
  [.defeq orRightEquation,
    .defeq orLeftEquation,
    .const ``Or.rec orRecConstant,
    .const ``Or.inr orRightConstant,
    .const ``Or.inl orLeftConstant,
    .const ``Or orConstant] ++ andObjects

theorem addOr_base : addOr (FiniteCertificates.environment andObjects) =
    some (FiniteCertificates.environment orObjects) := by
  unfold addOr
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment, ← FiniteAdmission.equation_environment]
  rfl

theorem or_base_ordered : (FiniteCertificates.environment orObjects).Ordered :=
  or_ordered and_base_ordered addOr_base

/-- The universe count and core type of native `Exists`, used for exact signature comparison. -/
def existsConstant : VConstant := nativeConstant% Exists
/-- The universe count and core type of native `Exists.intro`, used for exact signature comparison. -/
def existsIntroConstant : VConstant := nativeConstant% Exists.intro
/-- The universe count and core type of native `Exists.rec`, used for exact signature comparison. -/
def existsRecConstant : VConstant := nativeConstant% Exists.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def existsEquation : VDefEq :=
  vdefeq((α : Sort u) (p : α → Prop) (motive : Exists p → Prop)
    (r : (w : α) → (h : p w) → motive (Exists.intro w h)) (w : α) (h : p w) =>
    @Exists.rec.{u} α p motive r (Exists.intro w h) ≡ r w h)

/-- Insert the exact headers for `Exists`, `Exists.intro`, `Exists.rec`, then the displayed
computation equations if any. An occupied constant name causes failure. -/
def addExists (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Exists existsConstant
  let env ← env.addConst ``Exists.intro existsIntroConstant
  let env ← env.addConst ``Exists.rec existsRecConstant
  return (env.addDefEq existsEquation)

theorem exists_ordered {env env' : VEnv} (henv : env.Ordered) :
    addExists env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact (.defeq henv ⟨by type_tac, by type_tac⟩)

theorem exists_monotone {env env' : VEnv} (h : addExists env = some env') : env ≤ env' := by
  unfold addExists at h
  obtain ⟨e0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (VEnv.LE.trans (VEnv.addConst_le h0) (VEnv.LE.trans (VEnv.addConst_le h1) (VEnv.LE.trans (VEnv.addConst_le h2) VEnv.addDefEq_le)))

/-- Extend `orObjects` with `Exists.rec`, `Exists.intro`, `Exists` and the computation equations
listed here, in lookup order. -/
def existsObjects : List VObject :=
  [.defeq existsEquation,
    .const ``Exists.rec existsRecConstant,
    .const ``Exists.intro existsIntroConstant,
    .const ``Exists existsConstant] ++ orObjects

theorem addExists_base : addExists (FiniteCertificates.environment orObjects) =
    some (FiniteCertificates.environment existsObjects) := by
  unfold addExists
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem exists_base_ordered : (FiniteCertificates.environment existsObjects).Ordered :=
  exists_ordered or_base_ordered addExists_base

/-- The finite logical environment through existential introduction and elimination, extending the
arithmetic-operation declarations. -/
def objects : List VObject := existsObjects

theorem base_ordered : (FiniteCertificates.environment objects).Ordered := exists_base_ordered

theorem extends_arithmetic : FiniteCertificates.environment NatLtDefinition.objects ≤
    FiniteCertificates.environment objects :=
  VEnv.LE.trans (eq_monotone addEq_base)
    (VEnv.LE.trans (true_monotone addTrue_base)
      (VEnv.LE.trans (false_monotone addFalse_base)
        (VEnv.LE.trans (and_monotone addAnd_base)
          (VEnv.LE.trans (or_monotone addOr_base) (exists_monotone addExists_base)))))

theorem arithmetic_signature : LeanTyping.Signature (FiniteCertificates.environment objects) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end VibeMath.Research.LogicalAdmission
