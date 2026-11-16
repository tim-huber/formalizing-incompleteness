import Research.LogicalEliminators
import Research.CoreEquationData

/-!
Concrete Iff, Nonempty, and Subtype packages for standard classical reasoning.
Headers and constructor equations are checked in the core typing relation;
general inductive admission remains a separate obligation.
-/

open Lean4Lean

namespace VibeMath.Research.ClassicalAdmission

open NativeDeclarationData CoreEquationData VEnv

def iffConstant : VConstant := nativeConstant% Iff
def iffIntroConstant : VConstant := nativeConstant% Iff.intro
def iffRecConstant : VConstant := nativeConstant% Iff.rec

def iffEquation : VDefEq :=
  coreEquation((a b : Prop) (motive : Iff a b → Sort u)
    (r : (f : a → b) → (g : b → a) → motive (Iff.intro f g)) (f : a → b) (g : b → a) =>
    @Iff.rec.{u} a b motive r (Iff.intro f g) === r f g)

def addIff (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Iff iffConstant
  let env ← env.addConst ``Iff.intro iffIntroConstant
  let env ← env.addConst ``Iff.rec iffRecConstant
  return env.addDefEq iffEquation

theorem iff_ordered {env env' : VEnv} (henv : env.Ordered) :
    addIff env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact .defeq henv ⟨by type_tac, by type_tac⟩

theorem iff_monotone {env env' : VEnv} (h : addIff env = some env') : env ≤ env' := by
  unfold addIff at h
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact VEnv.LE.trans (VEnv.addConst_le h₁)
    (VEnv.LE.trans (VEnv.addConst_le h₂) (VEnv.LE.trans (VEnv.addConst_le h₃) VEnv.addDefEq_le))

def iffObjects : List VObject :=
  [.defeq iffEquation,
    .const ``Iff.rec iffRecConstant,
    .const ``Iff.intro iffIntroConstant,
    .const ``Iff iffConstant] ++ LogicalEliminators.objects

theorem addIff_base : addIff (FiniteCertificates.environment LogicalEliminators.objects) =
    some (FiniteCertificates.environment iffObjects) := by
  unfold addIff
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem iff_base_ordered : (FiniteCertificates.environment iffObjects).Ordered :=
  iff_ordered LogicalEliminators.base_ordered addIff_base

def nonemptyConstant : VConstant := nativeConstant% Nonempty
def nonemptyIntroConstant : VConstant := nativeConstant% Nonempty.intro
def nonemptyRecConstant : VConstant := nativeConstant% Nonempty.rec

def nonemptyEquation : VDefEq :=
  coreEquation((α : Sort u) (motive : Nonempty α → Prop)
    (r : (a : α) → motive (Nonempty.intro a)) (a : α) =>
    @Nonempty.rec.{u} α motive r (Nonempty.intro a) === r a)

def addNonempty (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Nonempty nonemptyConstant
  let env ← env.addConst ``Nonempty.intro nonemptyIntroConstant
  let env ← env.addConst ``Nonempty.rec nonemptyRecConstant
  return env.addDefEq nonemptyEquation

theorem nonempty_ordered {env env' : VEnv} (henv : env.Ordered) :
    addNonempty env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact .defeq henv ⟨by type_tac, by type_tac⟩

theorem nonempty_monotone {env env' : VEnv} (h : addNonempty env = some env') : env ≤ env' := by
  unfold addNonempty at h
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact VEnv.LE.trans (VEnv.addConst_le h₁)
    (VEnv.LE.trans (VEnv.addConst_le h₂) (VEnv.LE.trans (VEnv.addConst_le h₃) VEnv.addDefEq_le))

def nonemptyObjects : List VObject :=
  [.defeq nonemptyEquation,
    .const ``Nonempty.rec nonemptyRecConstant,
    .const ``Nonempty.intro nonemptyIntroConstant,
    .const ``Nonempty nonemptyConstant] ++ iffObjects

theorem addNonempty_base : addNonempty (FiniteCertificates.environment iffObjects) =
    some (FiniteCertificates.environment nonemptyObjects) := by
  unfold addNonempty
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem nonempty_base_ordered : (FiniteCertificates.environment nonemptyObjects).Ordered :=
  nonempty_ordered iff_base_ordered addNonempty_base

def subtypeConstant : VConstant := nativeConstant% Subtype
def subtypeMkConstant : VConstant := nativeConstant% Subtype.mk
def subtypeRecConstant : VConstant := nativeConstant% Subtype.rec

def subtypeEquation : VDefEq :=
  coreEquation((α : Sort u) (p : α → Prop) (motive : Subtype p → Sort v)
    (r : (a : α) → (h : p a) → motive (Subtype.mk a h)) (a : α) (h : p a) =>
    @Subtype.rec.{v, u} α p motive r (Subtype.mk a h) === r a h)

def addSubtype (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Subtype subtypeConstant
  let env ← env.addConst ``Subtype.mk subtypeMkConstant
  let env ← env.addConst ``Subtype.rec subtypeRecConstant
  return env.addDefEq subtypeEquation

theorem subtype_ordered {env env' : VEnv} (henv : env.Ordered) :
    addSubtype env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨h1, h0, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨h2, h1, h0, _⟩ ⟨⟩
  exact .defeq henv ⟨by type_tac, by type_tac⟩

theorem subtype_monotone {env env' : VEnv} (h : addSubtype env = some env') : env ≤ env' := by
  unfold addSubtype at h
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact VEnv.LE.trans (VEnv.addConst_le h₁)
    (VEnv.LE.trans (VEnv.addConst_le h₂) (VEnv.LE.trans (VEnv.addConst_le h₃) VEnv.addDefEq_le))

def subtypeObjects : List VObject :=
  [.defeq subtypeEquation,
    .const ``Subtype.rec subtypeRecConstant,
    .const ``Subtype.mk subtypeMkConstant,
    .const ``Subtype subtypeConstant] ++ nonemptyObjects

theorem addSubtype_base : addSubtype (FiniteCertificates.environment nonemptyObjects) =
    some (FiniteCertificates.environment subtypeObjects) := by
  unfold addSubtype
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [FiniteAdmission.addConstant_fresh _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment]
  rfl

theorem subtype_base_ordered : (FiniteCertificates.environment subtypeObjects).Ordered :=
  subtype_ordered nonempty_base_ordered addSubtype_base

def objects : List VObject := subtypeObjects

theorem base_ordered : (FiniteCertificates.environment objects).Ordered := subtype_base_ordered

theorem extends_logic : FiniteCertificates.environment LogicalEliminators.objects ≤
    FiniteCertificates.environment objects :=
  VEnv.LE.trans (iff_monotone addIff_base)
    (VEnv.LE.trans (nonempty_monotone addNonempty_base) (subtype_monotone addSubtype_base))

end VibeMath.Research.ClassicalAdmission
