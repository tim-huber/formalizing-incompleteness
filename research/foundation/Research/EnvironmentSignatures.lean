import Research.LeanTyping
import Research.PropositionalRules

/-! Transport the core interfaces along environment inclusion.
These facts require no declaration histories or incompleteness machinery. -/

open Lean4Lean

namespace VibeMath.Research

theorem LeanTyping.Signature.mono {env env' : VEnv}
    (A : LeanTyping.Signature env) (h : env ≤ env') : LeanTyping.Signature env' :=
  ⟨h.constants A.nat, h.constants A.zero, h.constants A.succ, h.constants A.add,
    h.constants A.mul, h.constants A.eq, h.constants A.lt, h.constants A.verum,
    h.constants A.falsum, h.constants A.and, h.constants A.or, h.constants A.existsConst⟩

theorem PropositionalRules.Signature.mono {env env' : VEnv}
    (S : PropositionalRules.Signature env) (h : env ≤ env') : PropositionalRules.Signature env' :=
  ⟨h.constants S.truth, h.constants S.falseElim, h.constants S.andIntro,
    h.constants S.andLeft, h.constants S.andRight, h.constants S.orLeft,
    h.constants S.orRight, h.constants S.orElim, h.constants S.excludedMiddle,
    h.constants S.falsum, h.constants S.orConst, h.defeqs S.negationDefinition⟩

end VibeMath.Research
