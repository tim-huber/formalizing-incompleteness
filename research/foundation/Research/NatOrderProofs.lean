import Research.NatLtDefinition
import Research.PeanoMinusBase

/-!
Arithmetic proofs inside the concrete core environment. In particular,
zeroLtOne supplies an actual object proof of one of the seventeen base axioms.
-/

open Lean4Lean

namespace VibeMath.Research.NatOrderProofs

open NatLtDefinition BetaTyping

/-- The core constant `Nat` with no universe arguments. -/
def number : VExpr := .const ``Nat []
/-- Apply the core natural-number successor constant to an expression. -/
def successor (n : VExpr) : VExpr := .app (.const ``Nat.succ []) n
/-- Construct the core natural-number non-strict-order proposition. -/
def le (n m : VExpr) : VExpr := LeanSyntax.binary ``Nat.le n m
/-- Construct the core natural-number strict-order proposition. -/
def lt (n m : VExpr) : VExpr := LeanSyntax.binary ``Nat.lt n m

variable {env : VEnv}
    (nat : env.constants ``Nat = some NatAdmission.natConstant)
    (succ : env.constants ``Nat.succ = some NatAdmission.succConstant)
    (leLookup : env.constants ``Nat.le = some NatLeAdmission.leConstant)

include nat succ leLookup in
theorem unfold_lt {Γ : List VExpr} {n m : VExpr}
    (ordered : env.Ordered) (equation : env.defeqs lessThan.toDefEq)
    (hn : env.HasType 0 Γ n number) (hm : env.HasType 0 Γ m number) :
    env.IsDefEq 0 Γ (lt n m) (le (successor n) m) (.sort .zero) := by
  have hδ : env.IsDefEq 0 Γ (.const ``Nat.lt []) lessThan.value lessThan.type :=
    .extra equation (ls := []) (by simp) rfl
  have inner : env.HasType 0 (number :: Γ)
      (.lam number (le (successor (.bvar 1)) (.bvar 0)))
      (.forallE number (.sort .zero)) := by type_tac
  have raw : env.HasType 0 (number :: number :: Γ)
      (le (successor (.bvar 1)) (.bvar 0)) (.sort .zero) := by type_tac
  have rawN := raw.instN ordered (.succ .zero) hn
  have firstBeta := VEnv.IsDefEq.beta inner hn
  have secondBeta := VEnv.IsDefEq.beta rawN hm
  have out := (VEnv.IsDefEq.appDF ((VEnv.IsDefEq.appDF hδ hn).trans firstBeta) hm).trans secondBeta
  simpa [lt, le, successor, number, LeanSyntax.binary, lessThan, VExpr.inst,
    VExpr.instVar, VExpr.inst_liftN_lo] using out

include nat succ leLookup in
theorem successor_greater {Γ : List VExpr} {n : VExpr}
    (ordered : env.Ordered) (equation : env.defeqs lessThan.toDefEq)
    (reflLookup : env.constants ``Nat.le.refl = some NatLeAdmission.reflConstant)
    (hn : env.HasType 0 Γ n number) :
    env.HasType 0 Γ (.app (.const ``Nat.le.refl []) (successor n)) (lt n (successor n)) := by
  have hs : env.HasType 0 Γ (successor n) number := by
    simpa [successor, number, VExpr.inst] using
      VEnv.HasType.app (by type_tac : env.HasType 0 Γ (.const ``Nat.succ []) (.forallE number number)) hn
  have hr : env.HasType 0 Γ (.app (.const ``Nat.le.refl []) (successor n))
      (le (successor n) (successor n)) := by
    have h := VEnv.HasType.app
      (by type_tac : env.HasType 0 Γ (.const ``Nat.le.refl [])
        (.forallE number (le (.bvar 0) (.bvar 0)))) hs
    simpa [le, LeanSyntax.binary, VExpr.inst, VExpr.instVar] using h
  exact .defeqDF (unfold_lt nat succ leLookup ordered equation hn hs).symm hr

theorem base_equation : (FiniteCertificates.environment objects).defeqs lessThan.toDefEq := by
  change VObject.defeq lessThan.toDefEq ∈ objects
  simp [objects, DefinitionAdmission.output]

/-- The first arithmetic base witness constructed in the modeled environment. -/
theorem zeroLtOne : LeanTarget.Provable (FiniteCertificates.environment objects)
    (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) := by
  refine ⟨.app (.const ``Nat.le.refl []) (successor (.const ``Nat.zero [])), ?_⟩
  exact successor_greater rfl rfl rfl base_ordered base_equation rfl
    (by have zero : (FiniteCertificates.environment objects).constants ``Nat.zero =
          some NatAdmission.zeroConstant := rfl
        type_tac)

/-- Later environment extensions preserve this arithmetic witness. -/
theorem zeroLtOne_of_extension {env : VEnv}
    (extension : FiniteCertificates.environment objects ≤ env) :
    LeanTarget.Provable env
      (LeanSyntax.formula FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom.zeroLtOne) := by
  obtain ⟨proof, checked⟩ := zeroLtOne
  exact ⟨proof, VEnv.HasType.mono extension checked⟩

end VibeMath.Research.NatOrderProofs
