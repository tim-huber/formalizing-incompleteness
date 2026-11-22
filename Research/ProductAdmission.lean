import Research.NatRecursorDefinitions

/-!
Concrete PUnit and PProd core packages required by Lean's native Nat.below and
Nat.brecOn definitions. Headers and recursor equations are proved well typed.
This constructs ordered core data; general inductive admission remains separate.
-/

open Lean4Lean

namespace VibeMath.Research.ProductAdmission

open NativeDeclarationData VEnv

/-- The universe count and core type of native `PUnit`, used for exact signature comparison. -/
def punitConstant : VConstant := nativeConstant% PUnit
/-- The universe count and core type of native `PUnit.unit`, used for exact signature comparison. -/
def unitConstant : VConstant := nativeConstant% PUnit.unit
/-- The universe count and core type of native `PUnit.rec`, used for exact signature comparison. -/
def unitRecConstant : VConstant := nativeConstant% PUnit.rec

/-- The universe count and core type of native `PProd`, used for exact signature comparison. -/
def pprodConstant : VConstant := nativeConstant% PProd
/-- The universe count and core type of native `PProd.mk`, used for exact signature comparison. -/
def mkConstant : VConstant := nativeConstant% PProd.mk
/-- The universe count and core type of native `PProd.rec`, used for exact signature comparison. -/
def prodRecConstant : VConstant := nativeConstant% PProd.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def unitEquation : VDefEq :=
  vdefeq((motive : PUnit.{u} → Sort v) (value : motive PUnit.unit) =>
    @PUnit.rec.{v, u} motive value PUnit.unit ≡ value)

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def prodEquation : VDefEq :=
  vdefeq((α : Sort u) (β : Sort v) (motive : PProd α β → Sort w)
    (branch : (a : α) → (b : β) → motive (PProd.mk a b)) (a : α) (b : β) =>
    @PProd.rec.{w, u, v} α β motive branch (PProd.mk a b) ≡ branch a b)

/-- Insert the exact headers for `PUnit`, `PUnit.unit`, `PUnit.rec`, then the displayed computation
equations if any. An occupied constant name causes failure. -/
def addUnit (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``PUnit punitConstant
  let env ← env.addConst ``PUnit.unit unitConstant
  let env ← env.addConst ``PUnit.rec unitRecConstant
  return env.addDefEq unitEquation

/-- Insert the exact headers for `PProd`, `PProd.mk`, `PProd.rec`, then the displayed computation
equations if any. An occupied constant name causes failure. -/
def addProd (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``PProd pprodConstant
  let env ← env.addConst ``PProd.mk mkConstant
  let env ← env.addConst ``PProd.rec prodRecConstant
  return env.addDefEq prodEquation

theorem unit_ordered {env env' : VEnv} (henv : env.Ordered) :
    addUnit env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv
    (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨punit, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨unit, punit, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨recursor, unit, punit, _⟩ ⟨⟩
  exact .defeq henv ⟨by type_tac, by type_tac⟩

theorem prod_ordered {env env' : VEnv} (henv : env.Ordered) :
    addProd env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv
    (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨pprod, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨constructorType, pprod, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨recursor, constructorType, pprod, _⟩ ⟨⟩
  exact .defeq henv ⟨by type_tac, by type_tac⟩

/-- Extend `NatRecursorDefinitions.objects` with `PUnit.rec`, `PUnit.unit`, `PUnit` and the
computation equations listed here, in lookup order. -/
def unitObjects : List VObject :=
  [.defeq unitEquation, .const ``PUnit.rec unitRecConstant,
    .const ``PUnit.unit unitConstant, .const ``PUnit punitConstant] ++ NatRecursorDefinitions.objects

/-- Extend `unitObjects` with `PProd.rec`, `PProd.mk`, `PProd` and the computation equations listed
here, in lookup order. -/
def objects : List VObject :=
  [.defeq prodEquation, .const ``PProd.rec prodRecConstant,
    .const ``PProd.mk mkConstant, .const ``PProd pprodConstant] ++ unitObjects

theorem addUnit_base : addUnit (FiniteCertificates.environment NatRecursorDefinitions.objects) =
    some (FiniteCertificates.environment unitObjects) := by
  unfold addUnit VEnv.addConst
  dsimp [FiniteCertificates.environment, FiniteCertificates.lookupConstant,
    NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, DefinitionAdmission.output,
    NatAdmission.objects, NatRecursorDefinitions.recOn, NatRecursorDefinitions.casesOn]
  congr 1
  apply VEnv.ext
  · funext name; rfl
  · funext df
    apply propext
    simp [unitObjects, VEnv.addDefEq, NatRecursorDefinitions.objects,
      NatRecursorDefinitions.recOnObjects, DefinitionAdmission.output, NatAdmission.objects,
      NatRecursorDefinitions.recOn, NatRecursorDefinitions.casesOn]

theorem addProd_base : addProd (FiniteCertificates.environment unitObjects) =
    some (FiniteCertificates.environment objects) := by
  unfold addProd VEnv.addConst
  dsimp [FiniteCertificates.environment, FiniteCertificates.lookupConstant,
    unitObjects, NatRecursorDefinitions.objects, NatRecursorDefinitions.recOnObjects, DefinitionAdmission.output,
    NatAdmission.objects, NatRecursorDefinitions.recOn, NatRecursorDefinitions.casesOn]
  congr 1
  apply VEnv.ext
  · funext name; rfl
  · funext df
    apply propext
    simp [objects, unitObjects, VEnv.addDefEq, NatRecursorDefinitions.objects,
      NatRecursorDefinitions.recOnObjects, DefinitionAdmission.output, NatAdmission.objects,
      NatRecursorDefinitions.recOn, NatRecursorDefinitions.casesOn]

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  prod_ordered (unit_ordered NatRecursorDefinitions.base_ordered addUnit_base) addProd_base

end VibeMath.Research.ProductAdmission
