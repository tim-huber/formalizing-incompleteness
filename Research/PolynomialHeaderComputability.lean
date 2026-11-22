import Research.PolynomialCoding
import Research.ListStateRecursion

/-! Primitive-recursive generation of arbitrary polynomial constructor and recursor headers. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialComputability

open PolynomialConstructors PolynomialRecursors PolynomialCoding

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem carrier_rule {n : α → Lean.Name} {u : α → VLevel} {a : α → VExpr}
    (hn : Primrec n) (hu : Primrec u) (ha : Primrec a) :
    Primrec (fun x => carrier (n x) (u x) (a x)) := by unfold carrier; primrec

@[primrec] theorem field_rule {n : α → Lean.Name} {u : α → VLevel} {a : α → VExpr} {f : α → Field}
    (hn : Primrec n) (hu : Primrec u) (ha : Primrec a) (hf : Primrec f) :
    Primrec (fun x => fieldType (n x) (u x) (a x) (f x)) := by
  unfold fieldType
  exact field_cases hf ha (carrier_rule hn hu ha)

end Rules

theorem telescope_primrec : Primrec₂ (fun fs (s : Lean.Name × VLevel × VExpr) =>
    telescope s.1 s.2.1 fs s.2.2) := by
  have h := ListStateRecursion.run_primrec
    (fun (s : Lean.Name × VLevel × VExpr) (_ : Field) => (s.1, s.2.1, s.2.2.lift))
    (fun s => carrier s.1 s.2.1 s.2.2)
    (fun s f r => VExpr.forallE (fieldType s.1 s.2.1 s.2.2 f) r)
    (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro fs s
  induction fs generalizing s <;> simp only [ListStateRecursion.run, telescope, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem telescope_rule {n : α → Lean.Name} {u : α → VLevel}
    {fs : α → List Field} {a : α → VExpr}
    (hn : Primrec n) (hu : Primrec u) (hf : Primrec fs) (ha : Primrec a) :
    Primrec (fun x => telescope (n x) (u x) (fs x) (a x)) :=
  telescope_primrec.comp hf (hn.pair (hu.pair ha))

@[primrec] theorem constructorHeader_rule {n : α → Lean.Name} {fs : α → List Field}
    (hn : Primrec n) (hf : Primrec fs) :
    Primrec (fun x => constructorHeader (n x) (fs x)) := by unfold constructorHeader; primrec

@[primrec] theorem motiveType_rule {n : α → Lean.Name} {u v : α → VLevel} {a : α → VExpr}
    (hn : Primrec n) (hu : Primrec u) (hv : Primrec v) (ha : Primrec a) :
    Primrec (fun x => motiveType (n x) (u x) (v x) (a x)) := by unfold motiveType; primrec

end Rules

theorem hypotheses_primrec : Primrec₂ (fun ts (s : VExpr × VExpr) => hypotheses s.1 s.2 ts) := by
  have h := ListStateRecursion.run_primrec
    (fun (s : VExpr × VExpr) (_ : VExpr) => s)
    (fun s => VExpr.app s.1 s.2)
    (fun s t r => VExpr.forallE (.app s.1 t) r.lift)
    (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro ts s
  induction ts <;> simp only [ListStateRecursion.run, hypotheses, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem hypotheses_rule {m t : α → VExpr} {ts : α → List VExpr}
    (hm : Primrec m) (ht : Primrec t) (hs : Primrec ts) :
    Primrec (fun x => hypotheses (m x) (t x) (ts x)) := hypotheses_primrec.comp hs (hm.pair ht)

end Rules

/-- State consists of family, universe, parameter, motive, constructor application, and tails. -/
abbrev MinorState := Lean.Name × VLevel × VExpr × VExpr × VExpr × List VExpr

theorem minorAux_primrec : Primrec₂ (fun fs (s : MinorState) =>
    minorAux s.1 s.2.1 fs s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2) := by
  let enter (s : MinorState) (f : Field) : MinorState :=
    (s.1, s.2.1, s.2.2.1.lift, s.2.2.2.1.lift, .app s.2.2.2.2.1.lift (.bvar 0),
      match f with
      | .parameter => s.2.2.2.2.2.map VExpr.lift
      | .recursive => s.2.2.2.2.2.map VExpr.lift ++ [.bvar 0])
  have he : Primrec₂ enter := by
    unfold enter
    refine Primrec.pair (by primrec) (Primrec.pair (by primrec)
      (Primrec.pair (by primrec) (Primrec.pair (by primrec) (Primrec.pair (by primrec) ?_))))
    apply field_cases (by primrec) <;> primrec
  have h := ListStateRecursion.run_primrec enter
    (fun s => hypotheses s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
    (fun s f r => VExpr.forallE (fieldType s.1 s.2.1 s.2.2.1 f) r)
    he (by primrec) (by primrec)
  apply h.of_eq
  intro fs s
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp only [ListStateRecursion.run, minorAux, enter, ih]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem minorAux_rule {n : α → Lean.Name} {u : α → VLevel}
    {fs : α → List Field} {a m c : α → VExpr} {ts : α → List VExpr}
    (hn : Primrec n) (hu : Primrec u) (hf : Primrec fs) (ha : Primrec a)
    (hm : Primrec m) (hc : Primrec c) (ht : Primrec ts) :
    Primrec (fun x => minorAux (n x) (u x) (fs x) (a x) (m x) (c x) (ts x)) :=
  minorAux_primrec.comp hf (hn.pair (hu.pair (ha.pair (hm.pair (hc.pair ht)))))

@[primrec] theorem minorType_rule {n : α → Lean.Name} {u : α → VLevel}
    {c : α → Constructor} {a m : α → VExpr}
    (hn : Primrec n) (hu : Primrec u) (hc : Primrec c) (ha : Primrec a) (hm : Primrec m) :
    Primrec (fun x => minorType (n x) (u x) (c x) (a x) (m x)) := by unfold minorType; primrec

end Rules

theorem recursorTail_primrec : Primrec₂ (fun cs (s : Lean.Name × VLevel × VExpr × VExpr) =>
    recursorTail s.1 s.2.1 cs s.2.2.1 s.2.2.2) := by
  have h := ListStateRecursion.run_primrec
    (fun (s : Lean.Name × VLevel × VExpr × VExpr) (_ : Constructor) =>
      (s.1, s.2.1, s.2.2.1.lift, s.2.2.2.lift))
    (fun s => VExpr.forallE (carrier s.1 s.2.1 s.2.2.1) (.app s.2.2.2.lift (.bvar 0)))
    (fun s c r => VExpr.forallE (minorType s.1 s.2.1 c s.2.2.1 s.2.2.2) r)
    (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro cs s
  induction cs generalizing s <;> simp only [ListStateRecursion.run, recursorTail, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem recursorTail_rule {n : α → Lean.Name} {u : α → VLevel}
    {cs : α → List Constructor} {a m : α → VExpr}
    (hn : Primrec n) (hu : Primrec u) (hc : Primrec cs) (ha : Primrec a) (hm : Primrec m) :
    Primrec (fun x => recursorTail (n x) (u x) (cs x) (a x) (m x)) :=
  recursorTail_primrec.comp hc (hn.pair (hu.pair (ha.pair hm)))

@[primrec] theorem recursorHeader_rule {n : α → Lean.Name} {cs : α → List Constructor}
    (hn : Primrec n) (hc : Primrec cs) :
    Primrec (fun x => recursorHeader (n x) (cs x)) := by unfold recursorHeader; primrec

end Rules

theorem declaration_primrec : Primrec₂ declaration := by
  have hc : Primrec (fun p : Lean.Name × Constructor =>
      ({ name := p.2.name, uvars := 1, type := (constructorHeader p.1 p.2.fields).type } : VConstVal)) :=
    constVal_mk (constructor_name_primrec.comp Primrec.snd)
      (constructorHeader_rule Primrec.fst (constructor_fields_primrec.comp Primrec.snd))
  have hcs : Primrec (fun p : Lean.Name × List Constructor => p.2.map fun c =>
      ({ name := c.name, uvars := 1, type := (constructorHeader p.1 c.fields).type } : VConstVal)) :=
    Primrec.list_map Primrec.snd
      (hc.comp₂ (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right))
  exact induct_mk (Primrec.const 1) (Primrec.const 1)
    (Primrec.list_cons.comp
      (inductive_mk (constVal_mk Primrec.fst (Primrec.const typeHeader)) hcs) (Primrec.const []))

theorem headers_primrec : Primrec₂ PolynomialAdmission.headers := by
  unfold PolynomialAdmission.headers headers constructorHeaders
  apply Primrec.list_append.comp
  · apply Primrec.list_cons.comp (Primrec.fst.pair (Primrec.const typeHeader))
    apply Primrec.list_map Primrec.snd
    exact (constructor_name_primrec.comp (Primrec.snd)).pair
      (constructorHeader_rule (Primrec.fst.comp Primrec.fst)
        (constructor_fields_primrec.comp Primrec.snd))
  · apply Primrec.list_cons.comp
    · exact (NameCoding.str_primrec.comp Primrec.fst (Primrec.const "rec")).pair
        (recursorHeader_rule Primrec.fst Primrec.snd)
    · exact Primrec.const []

end VibeMath.Research.PolynomialComputability
