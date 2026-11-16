import Research.EnvironmentSignatures
import Research.ExistentialRules
import Lean4Lean.Theory.Typing.Lemmas

/-! Named assumptions for arithmetic proof translation into a core environment.
No field assumes proof preservation, computability, or consistency. -/

open Lean4Lean

namespace VibeMath.Research

/-- The ordered environment, arithmetic syntax signature, propositional rules, and existential
headers required by deduction translation. -/
structure LogicalInterface (env : VEnv) : Prop where
  ordered : env.Ordered
  signature : LeanTyping.Signature env
  logic : PropositionalRules.Signature env
  existsIntro : env.constants ``Exists.intro = some ⟨1, ExistentialRules.existsIntroType⟩
  existsElim : env.constants ``Exists.elim = some ⟨1, ExistentialRules.existsElimType⟩

end VibeMath.Research
