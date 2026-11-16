import Research.LeanSyntax
import Research.ComputabilityRules
import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding

/-!
Computability of arithmetic syntax translation with Foundation's existing
encoding. The numerical translators may return arbitrary expressions on invalid
codes; their agreement with the typed source translation is proved separately.
-/

open Lean4Lean FFL.FirstOrder

namespace VibeMath.Research.TranslationComputability

/-- Extract the first element code from the successor-tagged list encoding of a relation or
function's arguments. -/
def first (v : Nat) : Nat := (v - 1).unpair.1
/-- Extract the second element code by following the encoded list's tail once. -/
def second (v : Nat) : Nat := ((v - 1).unpair.2 - 1).unpair.1

theorem first_le (v : Nat) : first v ≤ v :=
  (Nat.unpair_left_le _).trans (Nat.sub_le _ _)

theorem second_le (v : Nat) : second v ≤ v :=
  (Nat.unpair_left_le _).trans ((Nat.sub_le _ _).trans
    ((Nat.unpair_right_le _).trans (Nat.sub_le _ _)))

theorem first_vector (v : Fin 2 → Nat) : first (Matrix.vecToNat v) = v 0 := by
  simp [first, Matrix.vecToNat, Matrix.foldr_succ, Matrix.vecHead]

theorem second_vector (v : Fin 2 → Nat) : second (Matrix.vecToNat v) = v 1 := by
  simp [second, Matrix.vecToNat, Matrix.foldr_succ, Matrix.vecHead, Matrix.vecTail]

/-- Select the encoded argument list from the nested payload of an encoded arithmetic symbol
application. -/
def argsCode (d : Nat) : Nat := d.unpair.2.unpair.2.unpair.2

theorem argsCode_le (d : Nat) : argsCode d ≤ d :=
  (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

/-- Translate a natural-number term code directly into core syntax. Defaults make the function
total; correctness is asserted separately for valid source encodings. -/
def termCode : Nat → VExpr
  | 0 => .bvar 0
  | d + 1 =>
    if d.unpair.1 = 0 then .bvar d.unpair.2
    else if d.unpair.1 = 2 then
      if d.unpair.2.unpair.1 = 0 then
        if d.unpair.2.unpair.2.unpair.1 = 0 then .const ``Nat.zero []
        else .app (.const ``Nat.succ []) (.const ``Nat.zero [])
      else LeanSyntax.binary
        (if d.unpair.2.unpair.2.unpair.1 = 0 then ``Nat.add else ``Nat.mul)
        (termCode (first (argsCode d))) (termCode (second (argsCode d)))
    else .bvar 0
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le ((first_le _).trans (argsCode_le _))
  · exact Nat.lt_succ_of_le ((second_le _).trans (argsCode_le _))

theorem termCode_correct {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    termCode (Encodable.encode t) = LeanSyntax.term t := by
  change termCode t.toNat = LeanSyntax.term t
  induction t with
  | bvar i => simp [Semiterm.toNat, termCode, LeanSyntax.term]
  | fvar x => exact Empty.elim x
  | func f args ih =>
    cases f <;> simp [Semiterm.toNat, termCode, argsCode, LeanSyntax.term,
      first_vector, second_vector, ih, Encodable.encode]

@[local primrec] theorem binary_primrec {α : Type*} [Primcodable α]
    {n : α → Lean.Name} {a b : α → VExpr} (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => LeanSyntax.binary (n x) (a x) (b x)) := by
  unfold LeanSyntax.binary
  primrec

private def termStep (_ : Unit) (rs : List VExpr) : Option VExpr := some (
  if rs.length = 0 then .bvar 0
  else if (rs.length - 1).unpair.1 = 0 then .bvar (rs.length - 1).unpair.2
  else if (rs.length - 1).unpair.1 = 2 then
    if (rs.length - 1).unpair.2.unpair.1 = 0 then
      if (rs.length - 1).unpair.2.unpair.2.unpair.1 = 0 then .const ``Nat.zero []
      else .app (.const ``Nat.succ []) (.const ``Nat.zero [])
    else LeanSyntax.binary
      (if (rs.length - 1).unpair.2.unpair.2.unpair.1 = 0 then ``Nat.add else ``Nat.mul)
      (rs.getD (first (argsCode (rs.length - 1))) default)
      (rs.getD (second (argsCode (rs.length - 1))) default)
  else .bvar 0)

private theorem termStep_primrec : Primrec₂ termStep := by
  unfold termStep first second argsCode
  apply Primrec.option_some.comp
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec)
  · apply Primrec.ite (by primrec)
    · apply Primrec.ite (by primrec) <;> primrec
    · primrec
  · primrec

theorem termCode_primrec : Primrec termCode := by
  have h := Primrec.nat_strong_rec (fun _ : Unit => termCode) termStep_primrec (by
    intro a n
    cases n with
    | zero => simp [termStep, termCode]
    | succ d =>
      have h0 := Nat.lt_succ_of_le ((first_le _).trans (argsCode_le d))
      have h1 := Nat.lt_succ_of_le ((second_le _).trans (argsCode_le d))
      simp [termStep, termCode, List.getD_eq_getElem?_getD, h0, h1])
  exact h.comp (Primrec.const ()) Primrec.id

theorem term_primrec {n : Nat} : Primrec (LeanSyntax.term (n := n)) :=
  (termCode_primrec.comp Primrec.encode).of_eq termCode_correct

theorem termCode_toNat_correct {n : Nat} (t : Semiterm ℒₒᵣ Empty n) :
    termCode t.toNat = LeanSyntax.term t := termCode_correct t

/-- Translate the encoded relation tag and its two argument codes into natural-number equality or
strict order. -/
def relationCode (d : Nat) : VExpr :=
  if d.unpair.2.unpair.2.unpair.1 = 0 then
    .app (.app (.app (.const ``Eq [.succ .zero]) LeanSyntax.natType)
      (termCode (first (argsCode d)))) (termCode (second (argsCode d)))
  else LeanSyntax.binary ``Nat.lt
    (termCode (first (argsCode d))) (termCode (second (argsCode d)))

theorem relationCode_correct {arity n : Nat} (tag : Nat) (r : Language.ORing.Rel arity)
    (args : Fin arity → Semiterm ℒₒᵣ Empty n) :
    relationCode (Nat.pair tag (Nat.pair arity (Nat.pair (Encodable.encode r)
      (Matrix.vecToNat (fun i => Encodable.encode (args i)))))) = LeanSyntax.relation r args := by
  cases r <;> simp [relationCode, argsCode, first_vector, second_vector,
    termCode_toNat_correct, LeanSyntax.relation, Encodable.encode]

@[local primrec] theorem termCode_rule {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun x => termCode (f x)) := termCode_primrec.comp hf

theorem relationCode_primrec : Primrec relationCode := by
  unfold relationCode first second argsCode
  apply Primrec.ite (by primrec) <;> primrec

/-- Translate a natural-number formula code recursively by its constructor tag, with total defaults
outside valid source encodings. -/
def formulaCode : Nat → VExpr
  | 0 => LeanSyntax.falseExpr
  | d + 1 =>
    if d.unpair.1 = 0 then relationCode d
    else if d.unpair.1 = 1 then LeanSyntax.notExpr (relationCode d)
    else if d.unpair.1 = 2 then LeanSyntax.trueExpr
    else if d.unpair.1 = 3 then LeanSyntax.falseExpr
    else if d.unpair.1 = 4 then LeanSyntax.binary ``And
      (formulaCode d.unpair.2.unpair.1) (formulaCode d.unpair.2.unpair.2)
    else if d.unpair.1 = 5 then LeanSyntax.binary ``Or
      (formulaCode d.unpair.2.unpair.1) (formulaCode d.unpair.2.unpair.2)
    else if d.unpair.1 = 6 then .forallE LeanSyntax.natType (formulaCode d.unpair.2)
    else if d.unpair.1 = 7 then
      .app (.app (.const ``Exists [.succ .zero]) LeanSyntax.natType)
        (.lam LeanSyntax.natType (formulaCode d.unpair.2))
    else LeanSyntax.falseExpr
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem formulaCode_correct {n : Nat} (φ : Semisentence ℒₒᵣ n) :
    formulaCode (Encodable.encode φ) = LeanSyntax.formula φ := by
  change formulaCode φ.toNat = LeanSyntax.formula φ
  induction φ with
  | rel r args =>
    simpa only [Semiformula.toNat, formulaCode, Nat.unpair_pair,
      ite_eq_left, LeanSyntax.formula] using relationCode_correct 0 r args
  | nrel r args =>
    simp only [Semiformula.toNat, formulaCode, Nat.unpair_pair]
    simp only [Nat.reduceEqDiff, ite_eq_left]
    rw [relationCode_correct]
    rfl
  | verum | falsum => simp [Semiformula.toNat, formulaCode, LeanSyntax.formula]
  | and p q ihp ihq | or p q ihp ihq =>
    simp [Semiformula.toNat, formulaCode, LeanSyntax.formula, ihp, ihq]
  | all p ih | exs p ih => simp [Semiformula.toNat, formulaCode, LeanSyntax.formula, ih]

@[local primrec] theorem relationCode_rule {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun x => relationCode (f x)) := relationCode_primrec.comp hf

private def formulaStep (_ : Unit) (rs : List VExpr) : Option VExpr := some (
  if rs.length = 0 then LeanSyntax.falseExpr
  else if (rs.length - 1).unpair.1 = 0 then relationCode (rs.length - 1)
  else if (rs.length - 1).unpair.1 = 1 then LeanSyntax.notExpr (relationCode (rs.length - 1))
  else if (rs.length - 1).unpair.1 = 2 then LeanSyntax.trueExpr
  else if (rs.length - 1).unpair.1 = 3 then LeanSyntax.falseExpr
  else if (rs.length - 1).unpair.1 = 4 then LeanSyntax.binary ``And
    (rs.getD (rs.length - 1).unpair.2.unpair.1 default)
    (rs.getD (rs.length - 1).unpair.2.unpair.2 default)
  else if (rs.length - 1).unpair.1 = 5 then LeanSyntax.binary ``Or
    (rs.getD (rs.length - 1).unpair.2.unpair.1 default)
    (rs.getD (rs.length - 1).unpair.2.unpair.2 default)
  else if (rs.length - 1).unpair.1 = 6 then .forallE LeanSyntax.natType
    (rs.getD (rs.length - 1).unpair.2 default)
  else if (rs.length - 1).unpair.1 = 7 then
    .app (.app (.const ``Exists [.succ .zero]) LeanSyntax.natType)
      (.lam LeanSyntax.natType (rs.getD (rs.length - 1).unpair.2 default))
  else LeanSyntax.falseExpr)

private theorem formulaStep_primrec : Primrec₂ formulaStep := by
  unfold formulaStep LeanSyntax.notExpr
  apply Primrec.option_some.comp
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (relationCode_rule (by primrec))
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) (by primrec)
  apply Primrec.ite (by primrec) <;> primrec

theorem formulaCode_primrec : Primrec formulaCode := by
  have h := Primrec.nat_strong_rec (fun _ : Unit => formulaCode) formulaStep_primrec (by
    intro a n
    cases n with
    | zero => simp [formulaStep, formulaCode]
    | succ d =>
      have h0 := Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le d))
      have h1 := Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le d))
      have h2 := Nat.lt_succ_of_le (Nat.unpair_right_le d)
      simp [formulaStep, formulaCode, List.getD_eq_getElem?_getD, h0, h1, h2])
  exact h.comp (Primrec.const ()) Primrec.id

theorem formula_primrec {n : Nat} : Primrec (LeanSyntax.formula (n := n)) :=
  (formulaCode_primrec.comp Primrec.encode).of_eq formulaCode_correct

end VibeMath.Research.TranslationComputability
