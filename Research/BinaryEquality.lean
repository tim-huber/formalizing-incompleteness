import Research.LogicalDefinitions
import Research.BetaTypeTactic

/-! Equality congruence for the first argument of a binary function. Deriving
this directly by transport keeps later arithmetic proofs free of beta conversions
inside equality arguments. -/

open Lean4Lean

namespace VibeMath.Research.BinaryEquality

open NativeDeclarationData BetaTyping

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

universe u v w

/-- Change the first argument of a binary function along an equality. -/
theorem argument_left {α : Sort u} {β : Sort v} {γ : Sort w}
    (f : α → β → γ) (a b : α) (c : β) (h : Eq a b) : Eq (f a c) (f b c) :=
  @Eq.ndrec α a (fun b => Eq (f a c) (f b c)) (@Eq.refl γ (f a c)) b h

/-- Exported proof data; checking its modeled header and body remains explicit. -/
def declaration : VDefVal := nativeTheorem% VibeMath.Research.BinaryEquality.argument_left

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some LogicalAdmission.eqConstant)
    (reflLookup : env.constants ``Eq.refl = some LogicalAdmission.eqReflConstant)
    (ndrecLookup : env.constants ``Eq.ndrec = some LogicalDefinitions.ndrec.toVConstant)

include eqLookup in
theorem header : declaration.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup reflLookup ndrecLookup in
theorem body : env.HasType declaration.uvars [] declaration.value declaration.type := by beta_type

end VibeMath.Research.BinaryEquality
