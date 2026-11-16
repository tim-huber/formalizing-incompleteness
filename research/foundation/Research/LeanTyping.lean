import Research.LeanSyntax

/-!
# Typing the arithmetic translation

The signature records the types of the twelve standard constants used by the
translation. From these finite lookup facts, this file proves typing for ALL
arithmetic formulas, including nested binders, in Lean4Lean's typing judgment.
The lookup facts still need to be established for the eventual fixed target
environment. This theorem concerns typing, not the truth of arithmetic axioms.
-/

open FFL.FirstOrder Lean4Lean

namespace VibeMath.Research.LeanTyping

open LeanSyntax

/-- The core expression for `Prop`. -/
def propType : VExpr := .sort .zero
/-- The core type `Nat → Nat`. -/
def unaryNat : VExpr := .forallE natType natType
/-- The core type `Nat → Nat → Nat`. -/
def binaryNat : VExpr := .forallE natType unaryNat
/-- The core type `Nat → Nat → Prop`. -/
def binaryRelation : VExpr := .forallE natType (.forallE natType propType)
/-- The core type `Prop → Prop → Prop`. -/
def binaryConnective : VExpr := .forallE propType (.forallE propType propType)
/-- The universe-polymorphic header of equality, taking a type and two elements of it. -/
def eqType : VExpr := .forallE (.sort (.param 0))
  (.forallE (.bvar 0) (.forallE (.bvar 1) propType))
/-- The universe-polymorphic header of existential quantification over a type and its predicate. -/
def existsType : VExpr := .forallE (.sort (.param 0))
  (.forallE (.forallE (.bvar 0) propType) propType)

/-- Exact environment lookups for the arithmetic translation's type, term operations, relations, and
logical connectives. -/
structure Signature (env : VEnv) : Prop where
  nat : env.constants ``Nat = some ⟨0, .sort (.succ .zero)⟩
  zero : env.constants ``Nat.zero = some ⟨0, natType⟩
  succ : env.constants ``Nat.succ = some ⟨0, unaryNat⟩
  add : env.constants ``Nat.add = some ⟨0, binaryNat⟩
  mul : env.constants ``Nat.mul = some ⟨0, binaryNat⟩
  eq : env.constants ``Eq = some ⟨1, eqType⟩
  lt : env.constants ``Nat.lt = some ⟨0, binaryRelation⟩
  verum : env.constants ``True = some ⟨0, propType⟩
  falsum : env.constants ``False = some ⟨0, propType⟩
  and : env.constants ``And = some ⟨0, binaryConnective⟩
  or : env.constants ``Or = some ⟨0, binaryConnective⟩
  existsConst : env.constants ``Exists = some ⟨1, existsType⟩

private theorem const_zero {env : VEnv} {name : Lean.Name} {ty : VExpr}
    (h : env.constants name = some ⟨0, ty⟩) (Γ : List VExpr) :
    env.HasType 0 Γ (.const name []) (ty.instL []) :=
  .constDF h (by simp) (by simp) rfl .nil

private theorem const_one {env : VEnv} {name : Lean.Name} {ty : VExpr}
    (h : env.constants name = some ⟨1, ty⟩) (Γ : List VExpr) :
    env.HasType 0 Γ (.const name [.succ .zero]) (ty.instL [.succ .zero]) :=
  .constDF h (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)

namespace Signature

variable {env : VEnv} (S : Signature env)

include S in
theorem nat_typed (Γ : List VExpr) :
    env.HasType 0 Γ natType (.sort (.succ .zero)) := const_zero S.nat Γ

include S in
theorem false_typed (Γ : List VExpr) : env.HasType 0 Γ falseExpr propType :=
  const_zero S.falsum Γ

private theorem apply_closed {Γ : List VExpr} {f a A B : VExpr}
    (hf : env.HasType 0 Γ f (.forallE A B))
    (ha : env.HasType 0 Γ a A) (closed : B.Closed) :
    env.HasType 0 Γ (.app f a) B := by
  have h := VEnv.IsDefEq.appDF hf ha
  simpa only [closed.instN_eq (Nat.zero_le 0), VEnv.HasType] using h

private theorem binary_typed {Γ : List VExpr} {name : Lean.Name} {a b A B : VExpr}
    (hf : env.HasType 0 Γ (.const name []) (.forallE A (.forallE A B)))
    (ha : env.HasType 0 Γ a A) (hb : env.HasType 0 Γ b A)
    (closedA : A.Closed) (closedB : B.Closed) :
    env.HasType 0 Γ (binary name a b) B := by
  have closedArrow : (VExpr.forallE A B).Closed :=
    ⟨closedA, closedB.mono (Nat.zero_le 1)⟩
  exact apply_closed (apply_closed hf ha closedArrow) hb closedB

/-- A newest-first local context of `n` natural-number variables, all with the same closed type. -/
def natContext (n : Nat) : List VExpr := List.replicate n natType

private theorem lookup_nat {n : Nat} (i : Fin n) : Lookup (natContext n) i.val natType := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact .zero
    | succ i => exact .succ (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

include S in
theorem term_typed {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    env.HasType 0 (natContext n) (term t) natType := by
  induction t with
  | bvar i => exact .bvar (lookup_nat i)
  | fvar impossible => nomatch impossible
  | func f args ih =>
    cases f with
    | zero => exact const_zero S.zero _
    | one => exact apply_closed (const_zero S.succ _) (const_zero S.zero _) trivial
    | add => exact binary_typed (const_zero S.add _) (ih 0) (ih 1) trivial trivial
    | mul => exact binary_typed (const_zero S.mul _) (ih 0) (ih 1) trivial trivial

include S in
theorem relation_typed {arity n : Nat} (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) :
    env.HasType 0 (natContext n) (relation r args) propType := by
  cases r with
  | lt => exact binary_typed (const_zero S.lt _) (S.term_typed _) (S.term_typed _) trivial trivial
  | eq =>
    have heq := VEnv.IsDefEq.appDF (const_one S.eq (natContext n)) (S.nat_typed _)
    have heq' : env.HasType 0 (natContext n)
        (.app (.const ``Eq [.succ .zero]) natType) binaryRelation := by
      simpa [VEnv.HasType, eqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar,
        VExpr.liftN, binaryRelation, propType, natType] using heq
    exact apply_closed (apply_closed heq' (S.term_typed _) ⟨trivial, trivial⟩)
      (S.term_typed _) trivial

private theorem forall_prop {Γ : List VExpr} {p q : VExpr} {u : VLevel}
    (hu : u.WF 0) (hp : env.HasType 0 Γ p (.sort u))
    (hq : env.HasType 0 (p :: Γ) q propType) :
    env.HasType 0 Γ (.forallE p q) propType := by
  have h := VEnv.IsDefEq.forallEDF hp hq
  have levels : env.IsDefEq 0 Γ (.sort (.imax u .zero)) (.sort .zero)
      (.sort (.succ (.imax u .zero))) :=
    .sortDF ⟨hu, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels h

include S in
theorem not_typed {Γ : List VExpr} {p : VExpr}
    (hp : env.HasType 0 Γ p propType) : env.HasType 0 Γ (notExpr p) propType :=
  forall_prop (u := .zero) trivial hp (S.false_typed _)

include S in
theorem formula_typed {n : Nat} (p : Semisentence ℒₒᵣ n) :
    env.HasType 0 (natContext n) (formula p) propType := by
  induction p with
  | verum => exact const_zero S.verum _
  | falsum => exact S.false_typed _
  | rel r args => exact S.relation_typed r args
  | nrel r args => exact S.not_typed (S.relation_typed r args)
  | and p q ihp ihq => exact binary_typed (const_zero S.and _) ihp ihq trivial trivial
  | or p q ihp ihq => exact binary_typed (const_zero S.or _) ihp ihq trivial trivial
  | all p ih => exact forall_prop (u := .succ .zero) trivial (S.nat_typed _) ih
  | @exs n p ih =>
    have hex := VEnv.IsDefEq.appDF (const_one S.existsConst (natContext n)) (S.nat_typed _)
    have hex' : env.HasType 0 (natContext n)
        (.app (.const ``Exists [.succ .zero]) natType)
        (.forallE (.forallE natType propType) propType) := by
      simpa [VEnv.HasType, existsType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar,
        VExpr.liftN, propType, natType] using hex
    exact apply_closed hex' (.lamDF (S.nat_typed _) ih) trivial

include S in
theorem sentence_typed (p : ArithmeticSentence) :
    env.HasType 0 [] (formula p) (.sort .zero) := S.formula_typed p

#print axioms sentence_typed

end Signature

end VibeMath.Research.LeanTyping
