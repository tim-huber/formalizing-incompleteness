import Research.Substitution

/-!
# Connect Foundation's free-variable proof rules to the arithmetic translation

Foundation's sequent calculus uses numbered free variables and fresh-variable
shifts. A valuation replaces those variables with arithmetic terms in a finite
bound-variable context. These lemmas establish the eigenvariable and witness
substitution identities required to translate its quantified derivation rules.
-/

open FFL.FirstOrder FFL.FirstOrder.Rewriting Lean4Lean

namespace VibeMath.Research.SourceValuations

/-- Assign each source free-variable index an arithmetic term with `n` bound variables and no
remaining free variables. -/
abbrev Valuation (n : Nat) := Nat → Semiterm ℒₒᵣ Empty n

/-- Build the simultaneous source-language substitution determined by the valuation. -/
def rewrite {n : Nat} (v : Valuation n) : Rew ℒₒᵣ Nat 0 Empty n :=
  Rew.bind Fin.elim0 v

/-- Replace every free variable in a source proposition with its assigned arithmetic term. -/
def close {n : Nat} (v : Valuation n) (p : Proposition ℒₒᵣ) : Semisentence ℒₒᵣ n :=
  rewrite v ▹ p

@[simp] theorem close_neg {n : Nat} (v : Valuation n) (p : Proposition ℒₒᵣ) :
    close v (∼p) = ∼close v p := by simp [close]

@[simp] theorem close_and {n : Nat} (v : Valuation n) (p q : Proposition ℒₒᵣ) :
    close v (.and p q) = .and (close v p) (close v q) := rfl

@[simp] theorem close_or {n : Nat} (v : Valuation n) (p q : Proposition ℒₒᵣ) :
    close v (.or p q) = .or (close v p) (close v q) := rfl

@[simp] theorem close_all {n : Nat} (v : Valuation n) (p : Semiproposition ℒₒᵣ 1) :
    close v (.all p) = .all ((rewrite v).q ▹ p) := rfl

@[simp] theorem close_exs {n : Nat} (v : Valuation n) (p : Semiproposition ℒₒᵣ 1) :
    close v (.exs p) = .exs ((rewrite v).q ▹ p) := rfl

/-- The closed valuation assigning arithmetic zero to every free variable. -/
def closedValuation : Valuation 0 := fun _ => .func .zero Fin.elim0

@[simp] theorem close_sentence (v : Valuation 0) (φ : ArithmeticSentence) :
    close v (Rewriting.emb φ) = φ := by
  have composition : (rewrite v).comp Rew.emb = (Rew.id : Rew ℒₒᵣ Empty 0 Empty 0) := by
    ext i
    · exact Fin.elim0 i
    · exact Empty.elim i
  change rewrite v ▹ (Rew.emb ▹ φ) = φ
  rw [← TransitiveRewriting.comp_app, composition]
  simp

/-- Fresh variable 0 becomes the newest binder; old free variables shift. -/
def extend {n : Nat} (v : Valuation n) : Valuation (n + 1)
  | 0 => .bvar 0
  | k + 1 => Rew.bShift (v k)

theorem rewrite_free {n : Nat} (v : Valuation n) :
    (rewrite (extend v)).comp Rew.free = (rewrite v).q := by
  ext i
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [Rew.comp_app, rewrite, extend]
  · simp [Rew.comp_app, rewrite, extend]

/-- The eigenvariable premise of LK's universal rule becomes exactly the
body of the translated universal formula, in one more Nat variable. -/
theorem close_free {n : Nat} (v : Valuation n) (p : Semiproposition ℒₒᵣ 1) :
    close (extend v) p.free = (rewrite v).q ▹ p := by
  change rewrite (extend v) ▹ (Rew.free ▹ p) = _
  rw [← TransitiveRewriting.comp_app, rewrite_free]

theorem rewrite_shift {n : Nat} (v : Valuation n) :
    (rewrite (extend v)).comp Rew.shift = Rew.bShift.comp (rewrite v) := by
  ext i
  · exact Fin.elim0 i
  · simp [Rew.comp_app, rewrite, extend]

/-- All the other formulas in the eigenvariable premise acquire the matching
bound-variable shift; the fresh variable does not enter their meaning. -/
theorem close_shift {n : Nat} (v : Valuation n) (p : Proposition ℒₒᵣ) :
    close (extend v) p.shift = Rew.bShift ▹ close v p := by
  change rewrite (extend v) ▹ (Rew.shift ▹ p) = Rew.bShift ▹ (rewrite v ▹ p)
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, rewrite_shift]

private theorem substitute_shift {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    (Rew.subst (Fin.cons t Semiterm.bvar)).comp Rew.bShift =
      (Rew.id : Rew ℒₒᵣ Empty n Empty n) := by
  ext i
  · simp [Rew.comp_app]
  · exact Empty.elim i

theorem rewrite_instance {n : Nat} (v : Valuation n) (t : SyntacticTerm ℒₒᵣ) :
    (rewrite v).comp (Rew.subst ![t]) =
      (Rew.subst (Fin.cons (rewrite v t) Semiterm.bvar)).comp (rewrite v).q := by
  ext i
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [Rew.comp_app]
  · simp only [Rew.comp_app, Rew.subst_fvar, Rew.q_fvar]
    rw [← Rew.comp_app, substitute_shift]
    rfl

/-- Foundation's existential witness substitution becomes the very same
instantiation operation already proved to commute with Lean4Lean translation. -/
theorem close_instance {n : Nat} (v : Valuation n)
    (p : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    close v (p.subst ![t]) =
      LeanSyntax.instantiate ((rewrite v).q ▹ p) (rewrite v t) := by
  change rewrite v ▹ (Rew.subst ![t] ▹ p) =
    Rew.subst (Fin.cons (rewrite v t) Semiterm.bvar) ▹ ((rewrite v).q ▹ p)
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, rewrite_instance]

theorem translate_instance {n : Nat} (v : Valuation n)
    (p : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    LeanSyntax.formula (close v (p.subst ![t])) =
      (LeanSyntax.formula ((rewrite v).q ▹ p)).inst (LeanSyntax.term (rewrite v t)) := by
  rw [close_instance, LeanSyntax.formula_instantiate]

#print axioms close_free
#print axioms close_shift
#print axioms translate_instance

end VibeMath.Research.SourceValuations
