import Research.MutualMotiveTelescopes
import Research.DependentBinderComputability
import Research.NameCoding

/-! Effective generation of arbitrary indexed mutual-motive telescopes. -/

open Lean4Lean

namespace VibeMath.Research.MutualRecursors

open DependentComputability

/-- Preserve every family name, dependent index type, parameter application, and universe. -/
def familyEquivalence : Family ≃ Lean.Name × List VExpr × VExpr × VLevel where
  toFun f := (f.name, f.indices, f.expr, f.level)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFamily : Primcodable Family := Primcodable.ofEquiv _ familyEquivalence

theorem family_name_primrec : Primrec Family.name := Primrec.fst.comp Primrec.of_equiv
theorem family_indices_primrec : Primrec Family.indices :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)
theorem family_expr_primrec : Primrec Family.expr :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))
theorem family_level_primrec : Primrec Family.level :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

theorem family_motive_primrec : Primrec (fun p : Family × VLevel × Nat => p.1.motive p.2.1 p.2.2) :=
  motiveType_rule
    (telescopeLift_rule (family_indices_primrec.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
    (liftN_rule (family_expr_primrec.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
    (Primrec.fst.comp Primrec.snd)

/-- An arbitrary number of indexed mutual motives is generated primitive recursively. -/
theorem motives_primrec : Primrec (fun p : List Family × VLevel × Nat => motives p.2.1 p.1 p.2.2) := by
  have hj : Primrec (fun p : (VLevel × Nat) × Family × List VExpr =>
      p.2.1.motive p.1.1 p.1.2 :: p.2.2) :=
    Primrec.list_cons.comp
      (family_motive_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have h := ListStateRecursion.run_primrec
    (fun (s : VLevel × Nat) (_ : Family) => (s.1, s.2 + 1)) (fun _ => ([] : List VExpr))
    (fun s f rest => f.motive s.1 s.2 :: rest) (by primrec) (Primrec.const []) hj
  apply Primrec.of_eq h
  intro ⟨fs, v, depth⟩
  induction fs generalizing depth <;> simp only [ListStateRecursion.run, motives, *]

end VibeMath.Research.MutualRecursors
