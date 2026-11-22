import Research.Induction
import Research.FiniteCertificates
import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Typing.Meta
import Lean4Lean.Theory.Meta

/-!
The concrete natural-number inductive package: Nat, its two constructors,
its polymorphic recursor, and both computation equations. Every generated
constant and equation is checked in the core typing relation, and adding the
package preserves environment ordering. This is a concrete component for the
standard environment; it is not a replacement for general inductive admission
and is not yet a branch of SafeAdmission.Step.
-/

open Lean4Lean

namespace VibeMath.Research.NatAdmission

open VEnv

/-- The core header of `Nat`, a type with no universe parameters. -/
def natConstant : VConstant := vconst(Type)
/-- The core header of `Nat.zero`, a closed natural number. -/
def zeroConstant : VConstant := vconst(Nat)
/-- The core header of `Nat.succ`, a function from naturals to naturals. -/
def succConstant : VConstant := vconst(Nat → Nat)
/-- Universe count and core type of native `Nat.rec`; this records its signature, not an admission
proof. -/
def recConstant : VConstant := vconst(type_of% @Nat.rec)

/-- The explicit zero-parameter inductive declaration of `Nat`, with zero and successor constructors
in native order. -/
def declaration : VInductDecl :=
  { uvars := 0, nparams := 0, types := [
    { name := ``Nat, uvars := 0, type := natConstant.type, ctors := [
      { name := ``Nat.zero, uvars := 0, type := zeroConstant.type },
      { name := ``Nat.succ, uvars := 0, type := succConstant.type }] }] }

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def zeroEquation : VDefEq :=
  vdefeq((motive : Nat → Sort u) (z : motive Nat.zero)
    (s : (n : Nat) → motive n → motive (Nat.succ n)) =>
    @Nat.rec motive z s Nat.zero ≡ z)

/-- The core computation equation for the displayed recursor applied to its constructor, with
explicit binders and universe parameters. -/
def succEquation : VDefEq :=
  vdefeq((motive : Nat → Sort u) (z : motive Nat.zero)
    (s : (n : Nat) → motive n → motive (Nat.succ n)) (n : Nat) =>
    @Nat.rec motive z s (Nat.succ n) ≡ s n (@Nat.rec motive z s n))

/-- Insert the exact headers for `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, then the displayed
computation equations if any. An occupied constant name causes failure. -/
def add (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Nat natConstant
  let env ← env.addConst ``Nat.zero zeroConstant
  let env ← env.addConst ``Nat.succ succConstant
  let env ← env.addConst ``Nat.rec recConstant
  return (env.addDefEq zeroEquation).addDefEq succEquation

theorem recursor_type : recConstant = ⟨1, Induction.natRecType⟩ := rfl

theorem ordered {env env' : VEnv} (henv : env.Ordered) : add env = some env' → env'.Ordered := by
  refine with_addConst (cis := []) (hcis := ⟨⟩) henv
    (fun _ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨nat, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨_, nat, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  refine with_addConst henv (fun ⟨succ, zero, nat, _⟩ => ⟨_, by type_tac⟩) fun henv => ?_
  rintro ⟨recursor, succ, zero, nat, _⟩ ⟨⟩
  refine .defeq (.defeq henv ⟨?_, ?_⟩) ⟨?_, ?_⟩ <;> type_tac

theorem monotone {env env' : VEnv} (h : add env = some env') : env ≤ env' := by
  unfold add at h
  obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e₄, h₄, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact VEnv.LE.trans (VEnv.addConst_le h₁) (VEnv.LE.trans (VEnv.addConst_le h₂)
    (VEnv.LE.trans (VEnv.addConst_le h₃) (VEnv.LE.trans (VEnv.addConst_le h₄)
      (VEnv.LE.trans VEnv.addDefEq_le VEnv.addDefEq_le))))

/-- Finite core data for the concrete natural-number package. -/
def objects : List VObject :=
  [.defeq succEquation, .defeq zeroEquation,
    .const ``Nat.rec recConstant, .const ``Nat.succ succConstant,
    .const ``Nat.zero zeroConstant, .const ``Nat natConstant]

theorem add_empty : add VEnv.empty = some (FiniteCertificates.environment objects) := by
  unfold add VEnv.addConst
  dsimp [VEnv.empty]
  congr 1
  apply VEnv.ext
  · funext name
    rfl
  · funext df
    apply propext
    simp [VEnv.addDefEq, FiniteCertificates.environment, objects]

theorem base_ordered : (FiniteCertificates.environment objects).Ordered :=
  ordered .empty add_empty

theorem base_recursor : (FiniteCertificates.environment objects).constants ``Nat.rec =
    some ⟨1, Induction.natRecType⟩ := rfl

theorem base_zero_equation : (FiniteCertificates.environment objects).defeqs zeroEquation := by
  change VObject.defeq zeroEquation ∈ objects
  simp [objects]

theorem base_succ_equation : (FiniteCertificates.environment objects).defeqs succEquation := by
  change VObject.defeq succEquation ∈ objects
  simp [objects]

end VibeMath.Research.NatAdmission
