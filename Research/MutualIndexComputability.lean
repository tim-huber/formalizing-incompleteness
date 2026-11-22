import Research.MutualIndexCertificates
import Research.MutualEquationComputability

/-! The finite index obligations used by generated mutual headers and equations
are computed and checked by primitive-recursive functions.
-/

open Lean4Lean

namespace VibeMath.Research.MutualIndexCertificates

open DependentTelescope DependentArguments DependentMinors MutualHeaders
open DependentCoding DependentComputability MutualHeaderCoding MutualHeaderComputability

section Rules
variable {α β : Type*} [Primcodable α] [Primcodable β]

@[primrec] theorem context_rule {Γ ds : α → List VExpr} (hΓ : Primrec Γ) (hd : Primrec ds) :
    Primrec (fun a => context (Γ a) (ds a)) :=
  (Primrec.list_append.comp (Primrec.list_reverse.comp hd) hΓ).of_eq
    (fun a => (context_eq_reverse (Γ a) (ds a)).symm)

@[primrec] theorem filter_rule {xs : α → List β} {p : α → β → Bool}
    (hx : Primrec xs) (hp : Primrec₂ p) : Primrec (fun a => (xs a).filter (p a)) := by
  have hf : Primrec₂ (fun a b => if p a b then some b else none) :=
    Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  apply (Primrec.listFilterMap hx hf).of_eq
  intro a
  induction xs a with
  | nil => rfl
  | cons b bs ih => cases hb : p a b <;> simp [hb, ih]

@[primrec] theorem callRequest_rule {u depth : α → Nat} {Γ : α → List VExpr}
    {p : α → Plan} {c : α → Call} {f : α → Indexed}
    (hu : Primrec u) (hΓ : Primrec Γ) (hd : Primrec depth) (hp : Primrec p)
    (hc : Primrec c) (hf : Primrec f) :
    Primrec (fun a => callRequest (u a) (Γ a) (depth a) (p a) (c a) (f a)) := by
  unfold callRequest
  exact hu.pair
    ((context_rule (context_rule hΓ (plan_domains hp)) (argument_domains (call_argument hc))).pair
      ((telescopeLift_rule
        (telescopeLift_rule (telescopeLift_rule (indexed_indices hf) hd (Primrec.const 0))
          (Primrec.list_length.comp (plan_domains hp)) (Primrec.const 0))
        (Primrec.list_length.comp (argument_domains (call_argument hc))) (Primrec.const 0)).pair
        (argument_indices (call_argument hc))))

@[primrec] theorem resultRequest_rule {u depth : α → Nat} {Γ : α → List VExpr}
    {p : α → Plan} {f : α → Indexed} (hu : Primrec u) (hΓ : Primrec Γ)
    (hd : Primrec depth) (hp : Primrec p) (hf : Primrec f) :
    Primrec (fun a => resultRequest (u a) (Γ a) (depth a) (p a) (f a)) := by
  unfold resultRequest
  exact hu.pair ((context_rule hΓ (plan_domains hp)).pair
    ((telescopeLift_rule (telescopeLift_rule (indexed_indices hf) hd (Primrec.const 0))
      (Primrec.list_length.comp (plan_domains hp)) (Primrec.const 0)).pair (plan_resultIndices hp)))

end Rules

/-- Shared data while traversing all generated recursive-call/family pairs. -/
abbrev State := Nat × List VExpr × Nat × List Indexed × Plan

theorem calls_primrec : Primrec (fun p : State => calls p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hrow : Primrec (fun p : State × Call =>
      (p.1.2.2.2.1.filter fun f => decide
        (p.2.family = (f.signature p.1.2.2.1).expr.liftN p.1.2.2.2.2.domains.length)).map
        (callRequest p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2)) := by
    apply Primrec.list_map
    · apply filter_rule (by primrec)
      exact (Primrec.eq.comp (call_family (Primrec.snd.comp Primrec.fst))
        (liftN_rule (familyExpr_rule (signature_rule Primrec.snd (by primrec)))
          (Primrec.list_length.comp (plan_domains (by primrec))) (Primrec.const 0))).decide
    · have hm : Primrec (fun p : (State × Call) × Indexed =>
          callRequest p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.2 p.1.2 p.2) :=
        callRequest_rule (by primrec) (by primrec) (by primrec)
          (by primrec) (by primrec) Primrec.snd
      exact hm.to₂
  exact Primrec.list_flatMap (plan_calls (by primrec)) hrow.to₂

theorem requests_primrec : Primrec (fun p : State × Indexed =>
    requests p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) :=
  Primrec.list_cons.comp
    (resultRequest_rule (by primrec) (by primrec) (by primrec) (by primrec) Primrec.snd)
    (calls_primrec.comp Primrec.fst)

theorem headerCheck_primrec : Primrec (fun p : List VObject × Nat × List VExpr × List Indexed × VLevel × Plan × Indexed × Nat =>
    headerCheck p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  have hr : Primrec (fun p : List VObject × Nat × List VExpr × List Indexed × VLevel × Plan × Indexed × Nat =>
      ((p.2.1, context p.2.2.1 (motiveDomains p.2.2.2.1 p.2.2.2.2.1),
        p.2.2.2.1.length, p.2.2.2.1, p.2.2.2.2.2.1), p.2.2.2.2.2.2.1)) := by primrec
  exact ArgumentRequestLists.check_primrec.comp
    (Primrec.fst.pair ((requests_primrec.comp hr).pair (by primrec)))

/-- Group common context, mutual-prefix data, and one plan's certificate inputs. -/
abbrev EquationInput := (List VObject × Nat × List VExpr) ×
  (List MutualEquations.Entry × VLevel × List VExpr) × Plan × Indexed × Nat

theorem equationCheck_primrec : Primrec (fun p : EquationInput =>
    equationCheck p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2
      p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hr : Primrec (fun p : EquationInput =>
      ((p.1.2.1, context p.1.2.2
          (prefixDomains (MutualEquations.families p.2.1.1) p.2.1.2.1 p.2.1.2.2),
        (MutualEquations.families p.2.1.1).length + p.2.1.2.2.length,
        MutualEquations.families p.2.1.1, p.2.2.1), p.2.2.2.1)) := by primrec
  exact ArgumentRequestLists.check_primrec.comp
    ((Primrec.fst.comp Primrec.fst).pair ((requests_primrec.comp hr).pair (by primrec)))

end VibeMath.Research.MutualIndexCertificates
