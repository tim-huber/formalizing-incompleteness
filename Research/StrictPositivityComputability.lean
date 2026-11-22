import Research.StrictPositivity
import Research.ComputabilityRules

/-! Primitive-recursive strict-positivity checking over complete expression syntax.
One structural fold simultaneously computes independence, recursive-head validity,
and positivity. Its equivalence to the specification is proved, not assumed.
-/

open Lean4Lean

namespace VibeMath.Research.StrictPositivity

/-- Three finite Boolean observations used by the structural fold. -/
abbrev Scan := Bool × Bool × Bool

/-- An ordinary constant is independent; a declared family is a valid recursive head. -/
def scanConst (families : List Lean.Name) (n : Lean.Name) : Scan :=
  (!families.contains n, families.contains n, true)

/-- An application is positive only as an independent term or valid recursive application. -/
def scanApp (f a : Scan) : Scan :=
  (f.1 && a.1, f.2.1 && a.1, (f.1 && a.1) || (f.2.1 && a.1))

/-- A lambda is acceptable only when it has no declared-family occurrences. -/
def scanLam (A b : Scan) : Scan :=
  (A.1 && b.1, false, A.1 && b.1)

/-- A dependent function may recurse only in its codomain, never in its domain. -/
def scanForall (A B : Scan) : Scan :=
  (A.1 && B.1, false, A.1 && B.2.2)

/-- The checker is realized by a finite structural fold without a normalization oracle. -/
def scan (families : List Lean.Name) (e : VExpr) : Scan :=
  ExprCoding.fold id (fun _ _ => (true, false, true)) (fun _ _ => (true, false, true))
    (fun fs p => scanConst fs p.1) (fun _ p => scanApp p.1 p.2)
    (fun _ p => scanLam p.1 p.2) (fun _ p => scanForall p.1 p.2) families e

theorem scan_correct (families : List Lean.Name) (e : VExpr) :
    scan families e = (free families e, familyCheck families e, check families e) := by
  induction e with
  | bvar | sort => rfl
  | const n levels =>
    simp [scan, ExprCoding.fold, scanConst, free, familyCheck, check]
  | app f a ihf iha =>
    change scanApp (scan families f) (scan families a) = _
    rw [ihf, iha]
    rfl
  | lam A b ihA ihb =>
    change scanLam (scan families A) (scan families b) = _
    rw [ihA, ihb]
    simp [scanLam, free, familyCheck, check]
  | forallE A B ihA ihB =>
    change scanForall (scan families A) (scan families B) = _
    rw [ihA, ihB]
    have hfree : free families B = true → check families B = true := free_checked
    simp only [scanForall, free, familyCheck, check, Bool.or_false]
    congr 2
    cases hf : free families B <;> cases hc : check families B <;>
      simp_all

theorem scan_primrec : Primrec₂ scan := by
  have hm : PrimrecRel (fun (fs : List Lean.Name) n => n ∈ fs) :=
    (Primrec.eq (α := Lean.Name)).exists_mem_list.of_eq (by simp)
  have hcontains : Primrec₂ (fun (fs : List Lean.Name) n => fs.contains n) :=
    hm.decide.of_eq (fun fs n => by simp)
  have hc : Primrec₂ (fun (fs : List Lean.Name) (p : Lean.Name × List VLevel) =>
      scanConst fs p.1) :=
    (Primrec.not.comp (hcontains.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).pair
      ((hcontains.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair (Primrec.const true))
  have ha : Primrec₂ (fun (_ : List Lean.Name) (p : Scan × Scan) => scanApp p.1 p.2) := by
    unfold scanApp
    exact (Primrec.and.comp (by primrec) (by primrec)).pair
      ((Primrec.and.comp (by primrec) (by primrec)).pair
        (Primrec.or.comp (Primrec.and.comp (by primrec) (by primrec))
          (Primrec.and.comp (by primrec) (by primrec))))
  have hl : Primrec₂ (fun (_ : List Lean.Name) (p : Scan × Scan) => scanLam p.1 p.2) := by
    unfold scanLam
    exact (Primrec.and.comp (by primrec) (by primrec)).pair
      ((Primrec.const false).pair (Primrec.and.comp (by primrec) (by primrec)))
  have hf : Primrec₂ (fun (_ : List Lean.Name) (p : Scan × Scan) => scanForall p.1 p.2) := by
    unfold scanForall
    exact (Primrec.and.comp (by primrec) (by primrec)).pair
      ((Primrec.const false).pair (Primrec.and.comp (by primrec) (by primrec)))
  have h := ExprCoding.fold_primrec (false, false, false)
    (id : List Lean.Name → List Lean.Name)
    (fun _ _ => (true, false, true)) (fun _ _ => (true, false, true))
    (fun fs p => scanConst fs p.1) (fun _ p => scanApp p.1 p.2)
    (fun _ p => scanLam p.1 p.2) (fun _ p => scanForall p.1 p.2)
    Primrec.id (Primrec.const _) (Primrec.const _) hc
    ha hl hf
  exact h

theorem free_primrec : Primrec₂ free :=
  (Primrec.fst.comp₂ scan_primrec).of_eq (fun fs e => congrArg Prod.fst (scan_correct fs e))

theorem familyCheck_primrec : Primrec₂ familyCheck :=
  (Primrec.fst.comp₂ (Primrec.snd.comp₂ scan_primrec)).of_eq
    (fun fs e => congrArg (fun p : Scan => p.2.1) (scan_correct fs e))

/-- The sound and complete normalized-field positivity checker is primitive recursive. -/
theorem check_primrec : Primrec₂ check :=
  (Primrec.snd.comp₂ (Primrec.snd.comp₂ scan_primrec)).of_eq
    (fun fs e => congrArg (fun p : Scan => p.2.2) (scan_correct fs e))

end VibeMath.Research.StrictPositivity
