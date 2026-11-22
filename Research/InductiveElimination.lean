import Research.InductiveUniverses
import Research.ListStateRecursion
import Research.ComputabilityRules

/-! Elimination permission from checked normalized constructor metadata.
Each constructor supplies its actual field sort levels and final application
arguments. Connecting that metadata to declaration typing remains necessary.
The tests implement the native empty/singleton large-elimination and K criteria.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveElimination

open InductiveUniverses

/-- Constructor field sort levels and final result arguments, in their actual binding context. -/
abbrev Shape := List VLevel × List VExpr

/-- Every non-proof field must occur directly among the constructor's result arguments. -/
def fieldsInResult : List VLevel → List VExpr → Bool
  | [], _ => true
  | u :: rest, args => (alwaysZero u || args.contains (.bvar rest.length)) && fieldsInResult rest args

/-- The semantic singleton condition, with each field located by its actual de Bruijn index. -/
def Recoverable : List VLevel → List VExpr → Prop
  | [], _ => True
  | u :: rest, args => (u ≈ .zero ∨ VExpr.bvar rest.length ∈ args) ∧ Recoverable rest args

theorem fieldsInResult_iff (fields : List VLevel) (args : List VExpr) :
    fieldsInResult fields args = true ↔ Recoverable fields args := by
  induction fields <;> simp [fieldsInResult, Recoverable, alwaysZero_iff, *]

/-- A nonzero result eliminates freely; otherwise only a single empty or recoverable singleton family does. -/
def largeEliminator (result : VLevel) (numFamilies : Nat) (ctors : List Shape) : Bool :=
  neverZero result || (decide (numFamilies = 1) &&
    (decide (ctors = []) || (decide (ctors.length = 1) &&
      fieldsInResult (ctors[0]?.getD default).1 (ctors[0]?.getD default).2)))

/-- Logical large-elimination permission, separated from the executable flag. -/
def LargeAllowed (result : VLevel) (numFamilies : Nat) (ctors : List Shape) : Prop :=
  (∀ ls, 0 < result.eval ls) ∨ numFamilies = 1 ∧
    (ctors = [] ∨ ∃ c, ctors = [c] ∧ Recoverable c.1 c.2)

theorem largeEliminator_iff (result : VLevel) (numFamilies : Nat) (ctors : List Shape) :
    largeEliminator result numFamilies ctors = true ↔ LargeAllowed result numFamilies ctors := by
  cases ctors with
  | nil => simp [largeEliminator, LargeAllowed, neverZero_iff]
  | cons c cs =>
    cases cs <;> simp [largeEliminator, LargeAllowed, neverZero_iff, fieldsInResult_iff]

/-- Native K-target shape: one Prop family, one constructor, and no nonparameter fields. -/
def kTarget (result : VLevel) (numFamilies : Nat) (ctors : List Shape) : Bool :=
  alwaysZero result && decide (numFamilies = 1 ∧ ctors.map (fun c => c.1.length) = [0])

theorem kTarget_iff (result : VLevel) (numFamilies : Nat) (ctors : List Shape) :
    kTarget result numFamilies ctors = true ↔
      result ≈ .zero ∧ numFamilies = 1 ∧ ∃ args, ctors = [([], args)] := by
  cases ctors with
  | nil => simp [kTarget]
  | cons c cs =>
    rcases c with ⟨fields, args⟩
    cases cs <;> simp [kTarget, alwaysZero_iff, List.length_eq_zero_iff]

theorem fieldsInResult_primrec : Primrec₂ fieldsInResult := by
  have hm : PrimrecRel (fun (args : List VExpr) a => a ∈ args) :=
    (Primrec.eq (α := VExpr)).exists_mem_list.of_eq (by simp)
  have hcontains : Primrec₂ (fun (args : List VExpr) a => args.contains a) :=
    hm.decide.of_eq (fun args a => by simp)
  have hj : Primrec (fun p : List VExpr × VLevel × List VLevel × Bool =>
      (alwaysZero p.2.1 || p.1.contains (.bvar p.2.2.1.length)) && p.2.2.2) :=
    Primrec.and.comp
      (Primrec.or.comp (alwaysZero_primrec.comp (Primrec.fst.comp Primrec.snd))
        (hcontains.comp Primrec.fst (ComputabilityRules.bvar (by primrec)))) (by primrec)
  have h := ListStateRecursion.runWithTail_primrec
    (fun (args : List VExpr) (_ : VLevel) => args) (fun _ => true)
    (fun args u rest result => (alwaysZero u || args.contains (.bvar rest.length)) && result)
    (by primrec) (Primrec.const true) hj
  apply h.of_eq
  intro fields args
  induction fields <;> simp only [ListStateRecursion.runWithTail, fieldsInResult, *]

theorem largeEliminator_primrec : Primrec (fun p : VLevel × Nat × List Shape =>
    largeEliminator p.1 p.2.1 p.2.2) := by
  unfold largeEliminator
  apply Primrec.or.comp (neverZero_primrec.comp Primrec.fst)
  apply Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
  apply Primrec.or.comp (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
  exact Primrec.and.comp (Primrec.eq.decide.comp (by primrec) (Primrec.const 1))
    (fieldsInResult_primrec.comp (by primrec) (by primrec))

theorem kTarget_primrec : Primrec (fun p : VLevel × Nat × List Shape => kTarget p.1 p.2.1 p.2.2) := by
  unfold kTarget
  apply Primrec.and.comp (alwaysZero_primrec.comp Primrec.fst)
  apply PrimrecPred.decide
  exact (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).and
    (Primrec.eq.comp (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂) (Primrec.const [0]))

/-- Ordinary data fields hidden by a Prop existential do not grant large elimination. -/
example : largeEliminator .zero 1 [([.succ .zero, .zero], [])] = false := rfl

/-- A data field explicitly retained as an index satisfies the singleton condition. -/
example : largeEliminator .zero 1 [([.succ .zero], [.bvar 0])] = true := rfl

/-- A mutual Prop block does not gain large elimination from singleton constructor shapes. -/
example : largeEliminator .zero 2 [([], []), ([], [])] = false := rfl

end VibeMath.Research.InductiveElimination
