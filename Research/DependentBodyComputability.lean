import Research.DependentCoding
import Research.DependentBinderComputability

/-! Effective generation of indexed minor premises and complete computation bodies. -/

open Lean4Lean

namespace VibeMath.Research.DependentComputability

open DependentCoding RecursiveArguments DependentMinors PolynomialCoding

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem argumentLift_rule {a : α → Argument} {n k : α → Nat}
    (ha : Primrec a) (hn : Primrec n) (hk : Primrec k) :
    Primrec (fun x => (a x).lift (n x) (k x)) :=
  argument_mk (telescopeLift_rule (argument_domains ha) hn hk)
    (Primrec.list_map (argument_indices ha)
      ((liftN_rule Primrec.snd (hn.comp Primrec.fst)
        (Primrec.nat_add.comp (hk.comp Primrec.fst)
          (Primrec.list_length.comp (argument_domains (ha.comp Primrec.fst))))).to₂))

@[primrec] theorem argumentAt_rule {a : α → Argument} {f : α → VExpr}
    (ha : Primrec a) (hf : Primrec f) : Primrec (fun x => (a x).at (f x)) := by
  unfold Argument.at
  primrec

@[primrec] theorem argumentType_rule {a : α → Argument} {f : α → VExpr}
    (ha : Primrec a) (hf : Primrec f) : Primrec (fun x => (a x).type (f x)) := by
  unfold Argument.type
  primrec

@[primrec] theorem hypothesis_rule {a : α → Argument} {m f : α → VExpr}
    (ha : Primrec a) (hm : Primrec m) (hf : Primrec f) :
    Primrec (fun x => (a x).hypothesis (m x) (f x)) := by unfold Argument.hypothesis; primrec

@[primrec] theorem recursiveCall_rule {a : α → Argument} {r f : α → VExpr}
    (ha : Primrec a) (hr : Primrec r) (hf : Primrec f) :
    Primrec (fun x => (a x).recursiveCall (r x) (f x)) := by unfold Argument.recursiveCall; primrec

@[primrec] theorem callHypothesis_rule {c : α → Call} (hc : Primrec c) :
    Primrec (fun x => (c x).hypothesis) :=
  hypothesis_rule (call_argument hc) (call_motive hc) (call_field hc)

@[primrec] theorem callValue_rule {c : α → Call} (hc : Primrec c) :
    Primrec (fun x => (c x).value) :=
  recursiveCall_rule (call_argument hc) (call_recursor hc) (call_field hc)

end Rules

theorem hypotheses_primrec : Primrec₂ hypotheses := by
  have h := ListStateRecursion.run_primrec
    (fun (s : VExpr) (_ : VExpr) => s) id (fun _ H r => VExpr.forallE H r.lift)
    (by primrec) Primrec.id (by primrec)
  apply h.of_eq
  intro types result
  induction types <;> simp only [ListStateRecursion.run, hypotheses, id_eq, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem hypotheses_rule {ts : α → List VExpr} {r : α → VExpr}
    (ht : Primrec ts) (hr : Primrec r) :
    Primrec (fun x => hypotheses (ts x) (r x)) := hypotheses_primrec.comp ht hr

@[primrec] theorem familyAt_rule {p : α → Plan} {f : α → VExpr}
    (hp : Primrec p) (hf : Primrec f) :
    Primrec (fun x => (p x).familyAt (f x)) := by unfold Plan.familyAt; primrec

@[primrec] theorem constructorType_rule {p : α → Plan} {f : α → VExpr}
    (hp : Primrec p) (hf : Primrec f) :
    Primrec (fun x => (p x).constructorType (f x)) := by unfold Plan.constructorType; primrec

@[primrec] theorem result_rule {p : α → Plan} {m c : α → VExpr}
    (hp : Primrec p) (hm : Primrec m) (hc : Primrec c) :
    Primrec (fun x => (p x).result (m x) (c x)) := by unfold Plan.result; primrec

@[primrec] theorem minorType_rule {p : α → Plan} {m c : α → VExpr}
    (hp : Primrec p) (hm : Primrec m) (hc : Primrec c) :
    Primrec (fun x => (p x).minorType (m x) (c x)) := by unfold Plan.minorType; primrec

@[primrec] theorem equation_rule {p : α → Plan} {m c b r : α → VExpr}
    (hp : Primrec p) (hm : Primrec m) (hc : Primrec c) (hb : Primrec b) (hr : Primrec r) :
    Primrec (fun x => (p x).equation (m x) (c x) (b x) (r x)) := by unfold Plan.equation; primrec

end Rules

/-- Minor-premise generation has no bound on dependent field count or recursive-call count. -/
theorem minorType_primrec : Primrec (fun p : Plan × VExpr × VExpr => p.1.minorType p.2.1 p.2.2) := by
  primrec

/-- Both complete equation terms and their shared dependent type are generated effectively. -/
theorem equation_primrec : Primrec (fun p : Plan × VExpr × VExpr × VExpr × VExpr =>
    p.1.equation p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by primrec

end VibeMath.Research.DependentComputability
