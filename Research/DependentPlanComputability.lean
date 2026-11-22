import Research.DependentFieldComputability
import Research.DependentBodyComputability

/-! Effective synthesis of all recursive calls and complete constructor plans.
Motive and recursor lookup functions are parameterized by ordinary encodable
data; their effectiveness is explicit, without encoding function spaces.
-/

open Lean4Lean

namespace VibeMath.Research.DependentComputability

open DependentCoding RecursiveFieldParser RecursiveFieldSelection DependentConstructorPlans

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem familyExpr_rule {f : α → Family} (hf : Primrec f) :
    Primrec (fun x => (f x).expr) :=
  apply_rule (ComputabilityRules.const (family_name hf) (family_levels hf)) (family_parameters hf)

end Rules

variable {σ : Type*} [Primcodable σ]
  (motive recursor : σ → Lean.Name → VExpr) (hm : Primrec₂ motive) (hr : Primrec₂ recursor)

include hm hr

theorem makeCall_primrec : Primrec (fun p : σ × Nat × Nat × Selected =>
    makeCall (motive p.1) (recursor p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  have hs : Primrec (fun p : σ × Nat × Nat × Selected => p.2.2.2) := by primrec
  have hn : Primrec (fun p : σ × Nat × Nat × Selected => p.2.2.1 + 1) := by primrec
  exact call_mk
    (argumentLift_rule (selected_argument hs) hn (Primrec.const 0))
    (liftN_rule (familyExpr_rule (selected_family hs)) hn (Primrec.const 0))
    (liftN_rule (hm.comp Primrec.fst (family_name (selected_family hs)))
      (by primrec) (Primrec.const 0))
    (liftN_rule (hr.comp Primrec.fst (family_name (selected_family hs)))
      (by primrec) (Primrec.const 0))
    (ComputabilityRules.bvar (by primrec))

/-- Generate exactly the recursive field calls, retaining the original constructor order. -/
theorem calls_primrec : Primrec (fun p : σ × Nat × List (Option Selected) =>
    calls (motive p.1) (recursor p.1) p.2.1 p.2.2) := by
  have hmk := makeCall_primrec motive recursor hm hr
  have hj : Primrec (fun p : (σ × Nat) × Option Selected × List (Option Selected) × List DependentMinors.Call =>
      match p.2.1 with
      | none => p.2.2.2
      | some s => makeCall (motive p.1.1) (recursor p.1.1) p.1.2 p.2.2.1.length s :: p.2.2.2) := by
    have hs : Primrec₂ (fun
        (p : (σ × Nat) × Option Selected × List (Option Selected) × List DependentMinors.Call) s =>
        makeCall (motive p.1.1) (recursor p.1.1) p.1.2 p.2.2.1.length s :: p.2.2.2) :=
      (Primrec.list_cons.comp
      (hmk.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp
            (Primrec.snd.comp Primrec.fst)))).pair Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
    exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hs).of_eq (fun p => by cases p.2.1 <;> rfl)
  have h := ListStateRecursion.runWithTail_primrec
    (fun (s : σ × Nat) (_ : Option Selected) => s) (fun _ => ([] : List DependentMinors.Call))
    (fun s head tail result => match head with
      | none => result
      | some r => makeCall (motive s.1) (recursor s.1) s.2 tail.length r :: result)
    (by primrec) (Primrec.const []) hj
  apply (h.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))).of_eq
  intro ⟨s, n, rs⟩
  induction rs with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp only [ListStateRecursion.runWithTail, calls, *]

/-- Field parsing, target matching, and generation of the entire call list are primitive recursive. -/
theorem generate_primrec : Primrec (fun p : σ × List Lean.Name × List Family × Family × VExpr =>
    generate p.2.1 p.2.2.1 p.2.2.2.1 (motive p.1) (recursor p.1) p.2.2.2.2) := by
  unfold generate
  apply Primrec.option_bind (view_primrec.comp (by primrec))
  apply Primrec.ite
    (Primrec.eq.comp (matchesFamily_rule (by primrec) Primrec.snd) (Primrec.const true))
  · apply Primrec.option_bind
      (fields_primrec.comp (Primrec.pair (by primrec) (by primrec)) (view_domains Primrec.snd))
    apply Primrec.option_some.comp
    exact plan_mk (view_domains (by primrec))
      (argument_indices (argument_rule (by primrec) (by primrec)))
      ((calls_primrec motive recursor hm hr).comp
        (Primrec.pair (by primrec) (Primrec.pair (by primrec) Primrec.snd)))
  · exact Primrec.const none

end VibeMath.Research.DependentComputability
