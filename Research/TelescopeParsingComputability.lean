import Research.TelescopeParsing
import Research.RecursiveParserComputability

/-! Primitive-recursive extraction of complete dependent declaration telescopes. -/

open Lean4Lean

namespace VibeMath.Research.TelescopeParsing

/-- Retain the source subexpression while extracting its outer telescope. -/
abbrev State := VExpr × List VExpr × VExpr

private def leaf (e : VExpr) : State := (e, [], e)
private def appNode (p : State × State) : State := leaf (.app p.1.1 p.2.1)
private def lamNode (p : State × State) : State := leaf (.lam p.1.1 p.2.1)
private def forallNode (p : State × State) : State :=
  (.forallE p.1.1 p.2.1, p.1.1 :: p.2.2.1, p.2.2.2)

theorem telescope_primrec : Primrec telescope := by
  have h := ExprCoding.fold_primrec (default : State) (id : Unit → Unit)
    (fun _ i => leaf (.bvar i)) (fun _ u => leaf (.sort u))
    (fun _ p => leaf (.const p.1 p.2)) (fun _ p => appNode p)
    (fun _ p => lamNode p) (fun _ p => forallNode p)
    Primrec.id (by unfold leaf; primrec) (by unfold leaf; primrec)
    (by unfold leaf; primrec) (by unfold appNode leaf; primrec)
    (by unfold lamNode leaf; primrec) (by unfold forallNode; primrec)
  have he (e : VExpr) :
      ExprCoding.fold (id : Unit → Unit)
        (fun _ i => leaf (.bvar i)) (fun _ u => leaf (.sort u))
        (fun _ p => leaf (.const p.1 p.2)) (fun _ p => appNode p)
        (fun _ p => lamNode p) (fun _ p => forallNode p) () e = (e, telescope e) := by
    induction e <;> simp only [ExprCoding.fold, id_eq, *] <;> rfl
  exact (Primrec.snd.comp (h.comp (Primrec.const ()) Primrec.id)).of_eq
    (fun e => congrArg Prod.snd (he e))

theorem splitPrefix_primrec : Primrec₂ splitPrefix := by
  unfold splitPrefix
  dsimp only
  have hd : Primrec (fun p : Nat × VExpr => (telescope p.2).1) :=
    Primrec.fst.comp (telescope_primrec.comp Primrec.snd)
  have ht : Primrec (fun p : Nat × VExpr => (telescope p.2).2) :=
    Primrec.snd.comp (telescope_primrec.comp Primrec.snd)
  apply Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp hd))
  · exact Primrec.option_some.comp
      ((Primrec.list_take.comp Primrec.fst hd).pair
        (DependentComputability.foralls_primrec.comp (Primrec.list_drop.comp Primrec.fst hd) ht))
  · exact Primrec.const none

theorem strip_primrec : Primrec₂ strip := by
  unfold strip
  apply Primrec.option_bind
    (splitPrefix_primrec.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  apply Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  · exact Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)
  · exact Primrec.const none

theorem signature_primrec : Primrec signature := by
  have h := ExprCoding.cases_primrec
    (fun (_ : List VExpr) _ => (none : Option (List VExpr × VLevel)))
    (fun ds u => some (ds, u)) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (Primrec.const none) (by primrec) (Primrec.const none)
    (Primrec.const none) (Primrec.const none) (Primrec.const none)
  apply (h.comp (Primrec.fst.comp telescope_primrec) (Primrec.snd.comp telescope_primrec)).of_eq
  intro e
  unfold signature
  cases telescope e with
  | mk ds B => cases B <;> rfl

end VibeMath.Research.TelescopeParsing
