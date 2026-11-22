import Research.FiniteConstructorPlans

/-! Bind the generated minors and fill finite recursive-function slots afterward. -/

open Lean4Lean

namespace VibeMath.Research.FiniteConstructorPlans

/-- Shift existing motives under the minors and obtain recursive functions from a finite table. -/
def bindInterfaces (table : Table) (n : Nat) (recursors : Table) : Table :=
  table.map fun entry => (entry.1, entry.2.1.liftN n, recursor recursors entry.1)

theorem lookup_bindInterfaces (table : Table) (n : Nat) (recursors : Table) (name : Lean.Name) :
    lookup (bindInterfaces table n recursors) name =
      (lookup table name).map (fun data => (data.1.liftN n, recursor recursors name)) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    rcases entry with ⟨key, m, r⟩
    simp only [bindInterfaces, List.map_cons, lookup]
    split
    · rename_i heq
      subst name
      rfl
    · exact ih

/-- Every motive is exactly its old expression weakened beneath the minor binders. -/
theorem motive_bindInterfaces (table : Table) (n : Nat) (recursors : Table) (name : Lean.Name) :
    motive (bindInterfaces table n recursors) name = (motive table name).liftN n := by
  simp only [motive, lookup_bindInterfaces]
  cases lookup table name <;> rfl

theorem recursor_bindInterfaces {table : Table} {name : Lean.Name} {data : VExpr × VExpr}
    (h : lookup table name = some data) (n : Nat) (recursors : Table) :
    recursor (bindInterfaces table n recursors) name = recursor recursors name := by
  simp only [recursor, lookup_bindInterfaces, h, Option.map_some, Option.getD_some]

theorem available_bindInterfaces (table : Table) (n : Nat) (recursors : Table) (names : List Lean.Name) :
    available (bindInterfaces table n recursors) names = available table names := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    simp only [available, lookup_bindInterfaces, Option.isSome_map, ih]

/-- Filling the finite slots and shifting their motives is primitive recursive. -/
theorem bindInterfaces_primrec : Primrec (fun p : Table × Nat × Table => bindInterfaces p.1 p.2.1 p.2.2) :=
  Primrec.list_map Primrec.fst
    ((Primrec.fst.comp Primrec.snd).pair
      ((DependentComputability.liftN_rule (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)).pair
        (recursor_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))).to₂

end VibeMath.Research.FiniteConstructorPlans
