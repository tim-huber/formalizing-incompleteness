import Lean4Lean.Theory.Meta

/-!
Quote a closed computation equation as core data. The dedicated `===` delimiter
avoids conflicts with imported mathematical notations for `≡`. Reject incomplete
elaboration before conversion, rather than descending into error placeholders.
The result is syntax only; each use still requires independent core typing proofs.
-/

open Lean Lean.Meta Lean4Lean Lean4Lean.Meta Lean.Elab.Term

namespace VibeMath.Research.CoreEquationData

/-- Quote a binder-abstracted native equality into core reduction-equation data; the quotation
itself does not admit the equation. -/
syntax "coreEquation(" atomic(Parser.Term.funBinder* " => ") term " === " term ")" : term

elab_rules : term
  | `(coreEquation($args* => $a === $b)) => do
    toVExprWrapper none fun map => do
      let lhs ← elabTerm (← `(fun $args* => $a)) none
      let ty ← inferType lhs
      let rhs ← elabTerm (← `(fun $args* => $b)) ty
      let lhs ← elabForVExpr lhs
      let rhs ← elabForVExpr rhs
      let ty ← elabForVExpr ty
      if lhs.hasSorry || rhs.hasSorry || ty.hasSorry ||
          lhs.hasMVar || rhs.hasMVar || ty.hasMVar then
        throwError "Core equation contains incomplete elaboration"
      let ls := (← getLevelNames).reverse
      let l ← Lean4Lean.Meta.ofExpr ls map lhs
      let r ← Lean4Lean.Meta.ofExpr ls map rhs
      let t ← Lean4Lean.Meta.ofExpr ls map ty
      return toExpr ({ uvars := ls.length, lhs := l, rhs := r, type := t } : VDefEq)

end VibeMath.Research.CoreEquationData
