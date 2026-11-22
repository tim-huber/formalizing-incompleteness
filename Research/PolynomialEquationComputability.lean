import Research.PolynomialFieldComputability

/-! Primitive-recursive generation of every closed polynomial computation equation. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialComputability

open PolynomialConstructors PolynomialRecursors PolynomialEquations PolynomialCoding GeneratedEquations

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem fields_rule {n : α → Lean.Name} {u : α → VLevel} {c : α → Constructor}
    {a m b r : α → VExpr} (hn : Primrec n) (hu : Primrec u) (hc : Primrec c)
    (ha : Primrec a) (hm : Primrec m) (hb : Primrec b) (hr : Primrec r) :
    Primrec (fun x => fields (n x) (u x) (c x) (a x) (m x) (b x) (r x)) := by
  unfold fields
  primrec

end Rules

/-- Family, universe, selected constructor, type, motive, selected branch, and recursor. -/
abbrev RemainingState := Lean.Name × VLevel × Constructor × VExpr × VExpr × VExpr × VExpr

theorem remaining_primrec : Primrec₂ (fun cs (s : RemainingState) =>
    remaining s.1 s.2.1 s.2.2.1 cs s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2) := by
  have h := ListStateRecursion.run_primrec
    (fun (s : RemainingState) (_ : Constructor) =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1.lift, s.2.2.2.2.1.lift,
        s.2.2.2.2.2.1.lift, VExpr.app s.2.2.2.2.2.2.lift (.bvar 0)))
    (fun s => fields s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2)
    (fun s c (r : Body) => r.bind (minorType s.1 s.2.1 c s.2.2.2.1 s.2.2.2.2.1))
    (by primrec)
    (fields_rule (by primrec) (by primrec) (by primrec) (by primrec)
      (by primrec) (by primrec) (by primrec))
    (body_bind (minorType_rule (by primrec) (by primrec) (by primrec) (by primrec) (by primrec))
      (by primrec))
  apply h.of_eq
  intro cs s
  induction cs generalizing s <;> simp only [ListStateRecursion.run, remaining, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem remaining_rule {n : α → Lean.Name} {u : α → VLevel} {c : α → Constructor}
    {cs : α → List Constructor} {a m b r : α → VExpr}
    (hn : Primrec n) (hu : Primrec u) (hc : Primrec c) (hs : Primrec cs)
    (ha : Primrec a) (hm : Primrec m) (hb : Primrec b) (hr : Primrec r) :
    Primrec (fun x => remaining (n x) (u x) (c x) (cs x) (a x) (m x) (b x) (r x)) :=
  remaining_primrec.comp hs (hn.pair (hu.pair (hc.pair (ha.pair (hm.pair (hb.pair hr))))))

end Rules

theorem bodies_primrec : Primrec₂ (fun cs (s : FieldState) =>
    bodies s.1 s.2.1 cs s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  let join (s : FieldState) (c : Constructor) (cs : List Constructor) (rest : List Body) :=
    (remaining s.1 s.2.1 c cs s.2.2.1.lift s.2.2.2.1.lift (.bvar 0)
      (.app s.2.2.2.2.lift (.bvar 0))).bind (minorType s.1 s.2.1 c s.2.2.1 s.2.2.2.1) ::
      rest.map (Body.bind (minorType s.1 s.2.1 c s.2.2.1 s.2.2.2.1))
  have hj : Primrec (fun p : FieldState × Constructor × List Constructor × List Body =>
      join p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold join
    apply Primrec.list_cons.comp
    · apply body_bind
      · exact minorType_rule (by primrec) (by primrec) (by primrec) (by primrec) (by primrec)
      · exact remaining_rule (by primrec) (by primrec) (by primrec) (by primrec)
          (by primrec) (by primrec) (by primrec) (by primrec)
    · apply Primrec.list_map (by primrec)
      exact body_bind
        (minorType_rule (by primrec) (by primrec) (by primrec) (by primrec) (by primrec))
        (by primrec)
  have h := ListStateRecursion.runWithTail_primrec
    (fun (s : FieldState) (_ : Constructor) =>
      (s.1, s.2.1, s.2.2.1.lift, s.2.2.2.1.lift, VExpr.app s.2.2.2.2.lift (.bvar 0)))
    (fun _ => ([] : List Body)) join (by primrec) (Primrec.const []) hj
  apply h.of_eq
  intro cs s
  induction cs generalizing s <;> simp only [ListStateRecursion.runWithTail, bodies, join, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem bodies_rule {n : α → Lean.Name} {u : α → VLevel} {cs : α → List Constructor}
    {a m r : α → VExpr} (hn : Primrec n) (hu : Primrec u) (hc : Primrec cs)
    (ha : Primrec a) (hm : Primrec m) (hr : Primrec r) :
    Primrec (fun x => bodies (n x) (u x) (cs x) (a x) (m x) (r x)) :=
  bodies_primrec.comp hc (hn.pair (hu.pair (ha.pair (hm.pair hr))))

@[primrec] theorem recursorStart_rule {n : α → Lean.Name} (hn : Primrec n) :
    Primrec (fun x => recursorStart (n x)) := by
  unfold recursorStart
  apply ComputabilityRules.app (h1 := by primrec)
  apply ComputabilityRules.app (h1 := by primrec)
  exact ComputabilityRules.const (NameCoding.str_primrec.comp hn (Primrec.const "rec"))
    (Primrec.const _)

end Rules

/-- Generate exactly one fully closed equation for every constructor, effectively. -/
theorem equations_primrec : Primrec₂ equations := by unfold equations; primrec

/-- The complete package generator is primitive recursive for variable finite signatures. -/
theorem package_primrec : Primrec₂ PolynomialAdmission.package :=
  (Primrec.of_equiv_symm (e := GeneratedPackage.packageEquivalence)).comp
    (Primrec.pair headers_primrec equations_primrec)

end VibeMath.Research.PolynomialComputability
