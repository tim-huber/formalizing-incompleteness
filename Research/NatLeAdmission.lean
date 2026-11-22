import Research.NatMulDefinition

/-!
Concrete native Nat.le package, including its dependent recursor equations.
This proves ordering of the concrete core data, not general inductive admission.
-/

open Lean4Lean

namespace VibeMath.Research.NatLeAdmission

open NativeDeclarationData VEnv

/-- The universe count and core type of native `Nat.le`, used for exact signature comparison. -/
def leConstant : VConstant := nativeConstant% Nat.le
/-- The universe count and core type of native `Nat.le.refl`, used for exact signature comparison. -/
def reflConstant : VConstant := nativeConstant% Nat.le.refl
/-- The universe count and core type of native `Nat.le.step`, used for exact signature comparison. -/
def stepConstant : VConstant := nativeConstant% Nat.le.step
/-- The universe count and core type of native `Nat.le.rec`, used for exact signature comparison. -/
def recConstant : VConstant := nativeConstant% Nat.le.rec

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def reflEquation : VDefEq :=
  vdefeq((n : Nat) (motive : (a : Nat) → Nat.le n a → Prop)
    (r : motive n (@Nat.le.refl n))
    (s : {m : Nat} → (h : Nat.le n m) → motive m h →
      motive (Nat.succ m) (@Nat.le.step n m h)) =>
    @Nat.le.rec n motive r (@s) n (@Nat.le.refl n) ≡ r)

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def stepEquation : VDefEq :=
  vdefeq((n : Nat) (motive : (a : Nat) → Nat.le n a → Prop)
    (r : motive n (@Nat.le.refl n))
    (s : {m : Nat} → (h : Nat.le n m) → motive m h →
      motive (Nat.succ m) (@Nat.le.step n m h)) (m : Nat) (h : Nat.le n m) =>
    @Nat.le.rec n motive r (@s) (Nat.succ m) (@Nat.le.step n m h) ≡
      @s m h (@Nat.le.rec n motive r (@s) m h))

/-- Insert the exact headers for `Nat.le`, `Nat.le.refl`, `Nat.le.step`, `Nat.le.rec`, then the
displayed computation equations if any. An occupied constant name causes failure. -/
def add (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Nat.le leConstant
  let env ← env.addConst ``Nat.le.refl reflConstant
  let env ← env.addConst ``Nat.le.step stepConstant
  let env ← env.addConst ``Nat.le.rec recConstant
  return (env.addDefEq reflEquation).addDefEq stepEquation

theorem ordered {env env' : VEnv} (henv : env.Ordered)
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant) :
    add env = some env' → env'.Ordered := by
  refine with_addConst
    (cis := [.const ``Nat NatAdmission.natConstant, .const ``Nat.succ NatAdmission.succConstant])
    (hcis := ⟨nat, succ, trivial⟩) henv
    (fun ⟨nat, succ, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨le, nat, succ, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨reflexivity, le, nat, succ, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨step, reflexivity, le, nat, succ, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨recursor, step, reflexivity, le, nat, succ, _⟩ ⟨⟩
  refine .defeq (.defeq henv ⟨?_, ?_⟩) ⟨?_, ?_⟩ <;> type_tac

/-- Extend `NatMulDefinition.objects` with `Nat.le.rec`, `Nat.le.step`, `Nat.le.refl`, `Nat.le` and
the computation equations listed here, in lookup order. -/
def objects : List VObject :=
  [.defeq stepEquation, .defeq reflEquation,
    .const ``Nat.le.rec recConstant, .const ``Nat.le.step stepConstant,
    .const ``Nat.le.refl reflConstant, .const ``Nat.le leConstant] ++ NatMulDefinition.objects

theorem add_base : add (FiniteCertificates.environment NatMulDefinition.objects) =
    some (FiniteCertificates.environment objects) := by
  have extend (os : List VObject) (name : Lean.Name) (ci : VConstant)
      (fresh : FiniteCertificates.lookupConstant os name = none) :
      (FiniteCertificates.environment os).addConst name ci =
        some (FiniteCertificates.environment (.const name ci :: os)) := by
    rw [← FiniteAdmission.addConstant_correct]
    simp [FiniteAdmission.addConstant, fresh]
  unfold add
  rw [extend _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [extend _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [extend _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind]
  rw [extend _ _ _ rfl]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← FiniteAdmission.equation_environment, ← FiniteAdmission.equation_environment]
  rfl

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  ordered NatMulDefinition.base_ordered rfl rfl add_base

end VibeMath.Research.NatLeAdmission
