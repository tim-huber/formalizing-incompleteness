import Research.LogicalDefinitions
import Research.BetaTypeTactic

/-! Equality symmetry and composition, derived from transport. These exported
proofs have separately checked bodies and can be admitted in any environment
containing the equality primitives. -/

open Lean4Lean

namespace VibeMath.Research.EqualityCombinators

open NativeDeclarationData BetaTyping LogicalAdmission

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

universe u

/-- Reverse equality by transporting reflexivity. -/
theorem symmetry {α : Sort u} {a b : α} (h : Eq a b) : Eq b a :=
  @Eq.ndrec α a (fun b => Eq b a) (@Eq.refl α a) b h

/-- Compose equality by transporting the first equality along the second. -/
theorem transitivity {α : Sort u} {a b c : α} (h : Eq a b) (k : Eq b c) : Eq a c :=
  @Eq.ndrec α b (fun c => Eq a c) h c k

/-- Exported symmetry proof, awaiting separate header and body checks. -/
def symmetryProof : VDefVal := nativeTheorem% VibeMath.Research.EqualityCombinators.symmetry

/-- Exported transitivity proof, awaiting separate header and body checks. -/
def transitivityProof : VDefVal := nativeTheorem% VibeMath.Research.EqualityCombinators.transitivity

variable {env : VEnv}
    (eqLookup : env.constants ``Eq = some eqConstant)
    (reflLookup : env.constants ``Eq.refl = some eqReflConstant)
    (ndrecLookup : env.constants ``Eq.ndrec = some LogicalDefinitions.ndrec.toVConstant)

include eqLookup in
theorem symmetry_header : symmetryProof.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup in
theorem transitivity_header : transitivityProof.toVConstant.WF env := ⟨_, by beta_type⟩

include eqLookup reflLookup ndrecLookup in
theorem symmetry_body :
    env.HasType symmetryProof.uvars [] symmetryProof.value symmetryProof.type := by beta_type

include eqLookup ndrecLookup in
theorem transitivity_body :
    env.HasType transitivityProof.uvars [] transitivityProof.value transitivityProof.type := by beta_type

end VibeMath.Research.EqualityCombinators
