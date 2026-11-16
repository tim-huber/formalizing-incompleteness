import Research.JointProofs

/-! All translated arithmetic statements use only the twelve signature names,
so renaming private extension declarations leaves the statements unchanged. -/

open Lean4Lean FFL.FirstOrder

namespace VibeMath.Research.ArithmeticSupport

open LeanSyntax ConstantRenaming

/-- The exact constant-name vocabulary used by translated arithmetic terms and formulas. -/
def arithmeticNames : List Lean.Name :=
  [``Nat, ``Nat.zero, ``Nat.succ, ``Nat.add, ``Nat.mul, ``Eq, ``Nat.lt,
    ``True, ``False, ``And, ``Or, ``Exists]

/-- Every constant reference in the expression belongs to the arithmetic translation's vocabulary. -/
def Uses (e : VExpr) : Prop := ∀ n ∈ names e, n ∈ arithmeticNames

private theorem app {f a : VExpr} (hf : Uses f) (ha : Uses a) : Uses (.app f a) := by
  intro n hn
  exact (List.mem_append.mp hn).elim (hf n) (ha n)

private theorem forallE {A b : VExpr} (hA : Uses A) (hb : Uses b) : Uses (.forallE A b) := by
  intro n hn
  exact (List.mem_append.mp hn).elim (hA n) (hb n)

private theorem lam {A b : VExpr} (hA : Uses A) (hb : Uses b) : Uses (.lam A b) := by
  intro n hn
  exact (List.mem_append.mp hn).elim (hA n) (hb n)

private theorem const {n : Lean.Name} (hn : n ∈ arithmeticNames) (us : List VLevel) :
    Uses (.const n us) := by
  intro q hq
  have he : q = n := List.mem_singleton.mp hq
  exact he ▸ hn

private theorem binary_uses {name : Lean.Name} {a b : VExpr}
    (hn : name ∈ arithmeticNames) (ha : Uses a) (hb : Uses b) : Uses (binary name a b) :=
  app (app (const hn []) ha) hb

theorem term_uses {n : Nat} (t : Semiterm ℒₒᵣ Empty n) : Uses (term t) := by
  induction t with
  | bvar i => intro n hn; cases hn
  | fvar impossible => nomatch impossible
  | func f args ih =>
    cases f with
    | zero => exact const (by decide) []
    | one => exact app (const (by decide) []) (const (by decide) [])
    | add => exact binary_uses (by decide) (ih 0) (ih 1)
    | mul => exact binary_uses (by decide) (ih 0) (ih 1)

theorem relation_uses {arity n : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) : Uses (relation r args) := by
  cases r with
  | eq => exact app (app (app (const (by decide) _) (const (by decide) []))
      (term_uses _)) (term_uses _)
  | lt => exact binary_uses (by decide) (term_uses _) (term_uses _)

theorem formula_uses {n : Nat} (φ : Semisentence ℒₒᵣ n) : Uses (formula φ) := by
  induction φ with
  | verum => exact const (by decide) []
  | falsum => exact const (by decide) []
  | rel r args => exact relation_uses r args
  | nrel r args => exact forallE (relation_uses r args) (const (by decide) [])
  | and p q ihp ihq => exact binary_uses (by decide) ihp ihq
  | or p q ihp ihq => exact binary_uses (by decide) ihp ihq
  | all p ih => exact forallE (const (by decide) []) ih
  | exs p ih =>
    exact app (app (const (by decide) _) (const (by decide) [])) (lam (const (by decide) []) ih)

theorem signature_support (objects : List VObject)
    (A : LeanTyping.Signature (FiniteCertificates.environment objects)) :
    ∀ n ∈ arithmeticNames, n ∈ FiniteRenaming.support objects := by
  intro n hn
  simp only [arithmeticNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact HistoryAmalgamation.lookup_support A.nat
  · exact HistoryAmalgamation.lookup_support A.zero
  · exact HistoryAmalgamation.lookup_support A.succ
  · exact HistoryAmalgamation.lookup_support A.add
  · exact HistoryAmalgamation.lookup_support A.mul
  · exact HistoryAmalgamation.lookup_support A.eq
  · exact HistoryAmalgamation.lookup_support A.lt
  · exact HistoryAmalgamation.lookup_support A.verum
  · exact HistoryAmalgamation.lookup_support A.falsum
  · exact HistoryAmalgamation.lookup_support A.and
  · exact HistoryAmalgamation.lookup_support A.or
  · exact HistoryAmalgamation.lookup_support A.existsConst

theorem formula_supported (objects : List VObject)
    (A : LeanTyping.Signature (FiniteCertificates.environment objects))
    {n : Nat} (φ : Semisentence ℒₒᵣ n) : JointProofs.Supported objects (formula φ) :=
  fun n hn => signature_support objects A n (formula_uses φ n hn)

end VibeMath.Research.ArithmeticSupport
