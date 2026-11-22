import Lean4Lean.Theory.Typing.Meta

/-! Primitive-rule typing automation for generated declarations with symbolic names. -/

open Lean4Lean

namespace VibeMath.Research.GeneratedTyping

/-- Prove generated typing judgments by the primitive rules. Unlike upstream
`type_tac`, reduce universe side conditions before checking their decisions, so
symbolic declaration names do not obstruct closed arithmetic checks. -/
syntax (name := generatedType) "generated_type" : tactic
macro_rules | `(tactic| generated_type) => `(tactic|
  first
  | refine VEnv.HasType.forallE (u := ?_) (v := ?_) ?_ ?_ <;>
      [skip; skip; generated_type; generated_type]
  | refine VEnv.HasType.sort ?_; exact of_decide_eq_true rfl
  | refine VEnv.HasType.bvar ?_; lookup_tac
  | refine VEnv.HasType.app' (A := ?_) (B := ?_) ?_ ?_ ?_ <;>
      [skip; skip; generated_type; generated_type; exact rfl]
  | refine VEnv.HasType.const' (ci := ?_) ?_ ?_ ?_ ?_ <;>
      [skip; assumption; exact of_decide_eq_true rfl; exact of_decide_eq_true rfl; exact rfl]
  | refine VEnv.HasType.lam (u := ?_) ?_ ?_ <;> [skip; generated_type; generated_type])

end VibeMath.Research.GeneratedTyping
