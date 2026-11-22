import Research.ArgumentTypingRequests
import Research.DependentBinderComputability

/-! Dependent argument obligations and their numerical checking are primitive recursive. -/

open Lean4Lean

namespace VibeMath.Research.ArgumentTypingRequests

open CoreSteps

/-- Universe count, ambient context, and the unconsumed dependent domains. -/
abbrev State := Nat × List VExpr × List VExpr

private def enter (s : State) (a : VExpr) : State :=
  (s.1, s.2.1, DependentTelescope.instantiate a 0 s.2.2.tail)

private def finish (s : State) : Option (List Judgment) := if s.2.2 = [] then some [] else none

private def join (s : State) (a : VExpr) (result : Option (List Judgment)) : Option (List Judgment) := do
  let A ← s.2.2.head?
  let js ← result
  return (⟨s.1, s.2.1, a, a, A⟩ : Judgment) :: js

private theorem join_primrec : Primrec (fun p : State × VExpr × Option (List Judgment) =>
    join p.1 p.2.1 p.2.2) := by
  unfold join
  apply Primrec.option_bind (Primrec.list_head?.comp (by primrec))
  apply Primrec.option_bind (by primrec)
  apply Primrec.option_some.comp
  apply Primrec.list_cons.comp _ Primrec.snd
  primrec

/-- Later index-domain judgments incorporate all preceding argument substitutions effectively. -/
theorem generate_primrec : Primrec (fun p : State × List VExpr => generate p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have he : Primrec₂ enter := by
    unfold enter
    exact (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        (DependentComputability.telescopeInst_primrec.comp
          (Primrec.list_tail.comp (by primrec)) (Primrec.snd.pair (Primrec.const 0))))
  have hb : Primrec finish :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
      (Primrec.const (some [])) (Primrec.const none)
  have h := ListStateRecursion.run_primrec enter finish join he hb join_primrec
  apply (h.comp Primrec.snd Primrec.fst).of_eq
  rintro ⟨⟨U, Γ, ds⟩, args⟩
  induction args generalizing ds with
  | nil => cases ds <;> simp [ListStateRecursion.run, finish, generate]
  | cons a args ih =>
    cases ds with
    | nil => simp [ListStateRecursion.run, enter, join, generate]
    | cons A ds =>
      simp only [ListStateRecursion.run, enter, join, List.tail_cons, List.head?_cons,
        generate, ih, Option.bind_eq_bind, Option.bind_some]
      cases generate U Γ (DependentTelescope.instantiate a 0 ds) args <;> rfl

theorem check_primrec : Primrec (fun p : List VObject × State × List VExpr × Nat =>
    check p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2) := by
  have hr : Primrec (fun p : List VObject × State × List VExpr × Nat =>
      generate p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1) :=
    generate_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have ha : Primrec (fun p : (List VObject × State × List VExpr × Nat) × List Judgment =>
      (p.1.1, p.2, p.1.2.2.2)) := by primrec
  have h := Primrec.option_casesOn hr (Primrec.const false)
    (JudgmentCertificates.check_primrec.comp ha).to₂
  apply h.of_eq
  intro p
  unfold check
  cases generate p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 <;> rfl

end VibeMath.Research.ArgumentTypingRequests
