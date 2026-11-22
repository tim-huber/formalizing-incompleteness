import Research.RecursiveArguments

/-! Checked syntactic strict positivity for normalized constructor fields.
The mutually declared family names may occur only as the head of a recursive
application, whose parameters and indices contain none of those names, and
beneath dependent function binders whose domains also contain none of them.
Arity, parameter matching, universe bounds, normalization, nested-inductive
translation, and declaration admission remain separate obligations.
-/

open Lean4Lean

namespace VibeMath.Research.StrictPositivity

/-- Whether an expression contains none of the mutually declared family names. -/
def free (families : List Lean.Name) : VExpr → Bool
  | .bvar _ | .sort _ => true
  | .const n _ => !families.contains n
  | .app f a | .lam f a | .forallE f a => free families f && free families a

/-- A recursive head may take only arguments independent of the declared family names. -/
inductive FamilyApplication (families : List Lean.Name) : VExpr → Prop where
  | head {name : Lean.Name} {levels : List VLevel} : name ∈ families →
    FamilyApplication families (.const name levels)
  | app {f a : VExpr} : FamilyApplication families f → free families a = true →
    FamilyApplication families (.app f a)

/-- Strict positivity in the normalized field grammar, including dependent function arguments. -/
inductive Positive (families : List Lean.Name) : VExpr → Prop where
  | independent {e : VExpr} : free families e = true → Positive families e
  | recursive {e : VExpr} : FamilyApplication families e → Positive families e
  | forallE {A B : VExpr} : free families A = true → Positive families B →
    Positive families (.forallE A B)

/-- Recognize a declared-family head and check all its arguments for forbidden occurrences. -/
def familyCheck (families : List Lean.Name) : VExpr → Bool
  | .const n _ => families.contains n
  | .app f a => familyCheck families f && free families a
  | _ => false

/-- Structural positivity checking; it does not perform reduction or infer universes. -/
def check (families : List Lean.Name) : VExpr → Bool
  | e@(.forallE A B) => free families e || familyCheck families e ||
      (free families A && check families B)
  | e => free families e || familyCheck families e

theorem familyCheck_sound (families : List Lean.Name) (e : VExpr)
    (h : familyCheck families e = true) : FamilyApplication families e := by
  induction e with
  | const n levels => exact .head (by simpa [familyCheck] using h)
  | app f a ih _ =>
    have hs := Bool.and_eq_true_iff.mp h
    exact .app (ih hs.1) hs.2
  | bvar | sort | lam | forallE => cases h

theorem FamilyApplication.checked {families : List Lean.Name} {e : VExpr}
    (h : FamilyApplication families e) : familyCheck families e = true := by
  induction h with
  | head hn => simpa [familyCheck] using hn
  | app _ ha ih => simp only [familyCheck, ih, ha, Bool.and_self]

/-- Every accepted normal-form field has a strict-positivity derivation. -/
theorem check_sound (families : List Lean.Name) (e : VExpr)
    (h : check families e = true) : Positive families e := by
  induction e with
  | forallE A B _ ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with hf | hr
      · exact .independent hf
      · exact .recursive (familyCheck_sound families _ hr)
    · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      exact .forallE ha (ih hb)
  | bvar | sort | const | app | lam =>
    rcases Bool.or_eq_true_iff.mp h with hf | hr
    · exact .independent hf
    · exact .recursive (familyCheck_sound families _ hr)

theorem free_checked {families : List Lean.Name} {e : VExpr}
    (h : free families e = true) : check families e = true := by
  cases e <;> simp only [check, h, Bool.true_or]

theorem family_checked {families : List Lean.Name} {e : VExpr}
    (h : FamilyApplication families e) : check families e = true := by
  have hc := h.checked
  cases e <;> simp only [check, hc, Bool.or_true, Bool.true_or]

/-- The checker accepts every derivation in the stated normalized positivity grammar. -/
theorem check_complete {families : List Lean.Name} {e : VExpr} (h : Positive families e) :
    check families e = true := by
  induction h with
  | independent h => exact free_checked h
  | recursive h => exact family_checked h
  | forallE ha _ ih => simp only [check, ha, ih, Bool.and_self, Bool.or_true]

theorem check_iff (families : List Lean.Name) (e : VExpr) :
    check families e = true ↔ Positive families e := ⟨check_sound families e, check_complete⟩

/-- A recursive occurrence in a function's input is rejected, even if its output is positive. -/
theorem Positive.domain_free {families : List Lean.Name} {A B : VExpr}
    (h : Positive families (.forallE A B)) : free families A = true := by
  cases h with
  | independent h => exact (Bool.and_eq_true_iff.mp h).1
  | recursive h => cases h
  | forallE h _ => exact h

theorem negative_domain_rejected {families : List Lean.Name} {A B : VExpr}
    (h : free families A = false) : check families (.forallE A B) = false := by
  cases hc : check families (.forallE A B) with
  | false => rfl
  | true => have ht := (check_sound families _ hc).domain_free; simp [h] at ht

theorem free_lift (families : List Lean.Name) (e : VExpr) (n k : Nat) :
    free families (e.liftN n k) = free families e := by
  induction e generalizing k <;> simp only [VExpr.liftN, free, *]

theorem FamilyApplication.lift {families : List Lean.Name} {e : VExpr}
    (h : FamilyApplication families e) (n k : Nat) :
    FamilyApplication families (e.liftN n k) := by
  induction h with
  | head hn => exact .head hn
  | app _ ha ih => exact .app ih (by simpa only [free_lift] using ha)

theorem FamilyApplication.apply {families : List Lean.Name} {f : VExpr}
    (h : FamilyApplication families f) (args : List VExpr)
    (ha : ∀ a ∈ args, free families a = true) :
    FamilyApplication families (DependentArguments.apply f args) := by
  induction args generalizing f with
  | nil => exact h
  | cons a args ih =>
    exact ih (.app h (ha a (List.mem_cons_self ..)))
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem Positive.foralls {families : List Lean.Name} {B : VExpr}
    (domains : List VExpr) (hd : ∀ A ∈ domains, free families A = true)
    (hb : Positive families B) : Positive families (DependentTelescope.foralls domains B) := by
  induction domains with
  | nil => exact hb
  | cons A rest ih =>
    exact .forallE (hd A (List.mem_cons_self ..))
      (ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)))

/-- The generated function-valued recursive type is positive only with explicit
occurrence checks on every dependent domain and every index expression. -/
theorem recursive_argument_positive (families : List Lean.Name) (a : RecursiveArguments.Argument)
    {family : VExpr} (hf : FamilyApplication families family)
    (hd : ∀ A ∈ a.domains, free families A = true)
    (hi : ∀ i ∈ a.indices, free families i = true) : Positive families (a.type family) :=
  Positive.foralls a.domains hd (.recursive ((hf.lift a.domains.length 0).apply a.indices hi))

end VibeMath.Research.StrictPositivity
