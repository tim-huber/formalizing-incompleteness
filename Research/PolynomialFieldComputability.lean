import Research.PolynomialHeaderComputability

/-! Effective generation of the two field-bound equation sides and their shared type. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialComputability

open PolynomialConstructors PolynomialFields PolynomialCoding

theorem applyHypotheses_primrec : Primrec (fun p : VExpr × VExpr × List VExpr =>
    applyHypotheses p.1 p.2.1 p.2.2) := by
  have h := Primrec.list_foldl (show Primrec (fun p : VExpr × VExpr × List VExpr => p.2.2) by primrec)
    (show Primrec (fun p : VExpr × VExpr × List VExpr => p.2.1) by primrec)
    (show Primrec₂ (fun (p : VExpr × VExpr × List VExpr) (s : VExpr × VExpr) =>
      VExpr.app s.1 (.app p.1 s.2)) by primrec)
  apply h.of_eq
  intro ⟨rec, branch, ts⟩
  induction ts generalizing branch <;> simp only [List.foldl_cons, List.foldl_nil, applyHypotheses, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem applyHypotheses_rule {r b : α → VExpr} {ts : α → List VExpr}
    (hr : Primrec r) (hb : Primrec b) (ht : Primrec ts) :
    Primrec (fun x => applyHypotheses (r x) (b x) (ts x)) :=
  applyHypotheses_primrec.comp (hr.pair (hb.pair ht))

end Rules

/-- Family, universe, parameter, and two expressions evolving under field binders. -/
abbrev FieldState := Lean.Name × VLevel × VExpr × VExpr × VExpr

theorem resultType_primrec : Primrec₂ (fun fs (s : FieldState) =>
    resultType s.1 s.2.1 fs s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  have h := ListStateRecursion.run_primrec
    (fun (s : FieldState) (_ : Field) =>
      (s.1, s.2.1, s.2.2.1.lift, s.2.2.2.1.lift, VExpr.app s.2.2.2.2.lift (.bvar 0)))
    (fun s => VExpr.app s.2.2.2.1 s.2.2.2.2)
    (fun s f r => VExpr.forallE (fieldType s.1 s.2.1 s.2.2.1 f) r)
    (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro fs s
  induction fs generalizing s <;> simp only [ListStateRecursion.run, resultType, *]

theorem left_primrec : Primrec₂ (fun fs (s : FieldState) =>
    left s.1 s.2.1 fs s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  have h := ListStateRecursion.run_primrec
    (fun (s : FieldState) (_ : Field) =>
      (s.1, s.2.1, s.2.2.1.lift, VExpr.app s.2.2.2.1.lift (.bvar 0), s.2.2.2.2.lift))
    (fun s => VExpr.app s.2.2.2.2 s.2.2.2.1)
    (fun s f r => VExpr.lam (fieldType s.1 s.2.1 s.2.2.1 f) r)
    (by primrec) (by primrec) (by primrec)
  apply h.of_eq
  intro fs s
  induction fs generalizing s <;> simp only [ListStateRecursion.run, left, *]

theorem right_primrec : Primrec₂ (fun fs (s : MinorState) =>
    right s.1 s.2.1 fs s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2) := by
  let enter (s : MinorState) (f : Field) : MinorState :=
    (s.1, s.2.1, s.2.2.1.lift, .app s.2.2.2.1.lift (.bvar 0), s.2.2.2.2.1.lift,
      match f with
      | .parameter => s.2.2.2.2.2.map VExpr.lift
      | .recursive => s.2.2.2.2.2.map VExpr.lift ++ [.bvar 0])
  have he : Primrec₂ enter := by
    unfold enter
    refine Primrec.pair (by primrec) (Primrec.pair (by primrec)
      (Primrec.pair (by primrec) (Primrec.pair (by primrec) (Primrec.pair (by primrec) ?_))))
    apply field_cases (by primrec) <;> primrec
  have h := ListStateRecursion.run_primrec enter
    (fun s => applyHypotheses s.2.2.2.2.1 s.2.2.2.1 s.2.2.2.2.2)
    (fun s f r => VExpr.lam (fieldType s.1 s.2.1 s.2.2.1 f) r)
    he (by primrec) (by primrec)
  apply h.of_eq
  intro fs s
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => cases f <;> simp only [ListStateRecursion.run, right, enter, ih]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem resultType_rule {n : α → Lean.Name} {u : α → VLevel} {fs : α → List Field}
    {a m c : α → VExpr} (hn : Primrec n) (hu : Primrec u) (hf : Primrec fs)
    (ha : Primrec a) (hm : Primrec m) (hc : Primrec c) :
    Primrec (fun x => resultType (n x) (u x) (fs x) (a x) (m x) (c x)) :=
  resultType_primrec.comp hf (hn.pair (hu.pair (ha.pair (hm.pair hc))))

@[primrec] theorem left_rule {n : α → Lean.Name} {u : α → VLevel} {fs : α → List Field}
    {a c r : α → VExpr} (hn : Primrec n) (hu : Primrec u) (hf : Primrec fs)
    (ha : Primrec a) (hc : Primrec c) (hr : Primrec r) :
    Primrec (fun x => left (n x) (u x) (fs x) (a x) (c x) (r x)) :=
  left_primrec.comp hf (hn.pair (hu.pair (ha.pair (hc.pair hr))))

@[primrec] theorem right_rule {n : α → Lean.Name} {u : α → VLevel} {fs : α → List Field}
    {a b r : α → VExpr} {ts : α → List VExpr} (hn : Primrec n) (hu : Primrec u) (hf : Primrec fs)
    (ha : Primrec a) (hb : Primrec b) (hr : Primrec r) (ht : Primrec ts) :
    Primrec (fun x => right (n x) (u x) (fs x) (a x) (b x) (r x) (ts x)) :=
  right_primrec.comp hf (hn.pair (hu.pair (ha.pair (hb.pair (hr.pair ht)))))

end Rules

end VibeMath.Research.PolynomialComputability
