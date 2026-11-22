import Research.LevelSmallModel

/-!
Semantic universe equality is primitive recursive. The finite search here is a
proof of computability, not a proposed replacement for the fast normalizer.
-/

open Lean4Lean

namespace VibeMath.Research.LevelSmallModel

/-- All assignments of the requested length whose entries lie between zero and the supplied bound,
inclusive. -/
def samples (bound : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range (bound + 1)).flatMap fun i => (samples bound n).map (i :: ·)

theorem mem_samples (bound n : Nat) (ls : List Nat) :
    ls ∈ samples bound n ↔ ls.length = n ∧ ∀ k ∈ ls, k ≤ bound := by
  induction n generalizing ls with
  | zero => cases ls <;> simp [samples]
  | succ n ih =>
    cases ls with
    | nil => simp [samples]
    | cons k ls =>
      simp only [samples, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, exists_eq_right_right, List.length_cons, Nat.add_right_cancel_iff,
        List.forall_mem_cons]
      simp [ih, Nat.lt_succ_iff, and_left_comm]

theorem samples_primrec : Primrec₂ samples := by
  have hs : Primrec₂ (fun b (p : Nat × List (List Nat)) =>
      (List.range (b + 1)).flatMap fun i => p.2.map (i :: ·)) := by
    apply Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right
  apply (Primrec.nat_rec (Primrec.const [[]]) hs).of_eq
  intro b n
  induction n <;> simp [samples, *]

theorem height_primrec : Primrec height := by
  have h := LevelCoding.fold_primrec (fun _ : Unit => 0) (fun _ _ => 0)
    (fun _ n => n + 1) (fun _ p => max p.1 p.2) (fun _ p => max p.1 p.2)
    (Primrec.const 0) (Primrec.const 0) (Primrec.succ.comp₂ Primrec₂.right)
    (Primrec.nat_max.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
    (Primrec.nat_max.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))
  apply (h.comp (Primrec.const ()) Primrec.id).of_eq
  intro u
  dsimp only [id]
  induction u <;> simp only [LevelCoding.fold, height, *]

theorem assignmentLength_primrec : Primrec₂ assignmentLength :=
  Primrec.nat_max.comp (LevelCoding.bound_primrec.comp Primrec.fst)
    (LevelCoding.bound_primrec.comp Primrec.snd)

theorem assignmentBound_primrec : Primrec₂ assignmentBound :=
  Primrec.nat_add.comp (Primrec.nat_max.comp (height_primrec.comp Primrec.fst)
    (height_primrec.comp Primrec.snd)) (Primrec.const 2)

/-- Compare universe evaluations on the complete bounded assignment set justified by the small-model
theorem. -/
def check (u v : VLevel) : Bool :=
  (samples (assignmentBound u v) (assignmentLength u v)).all fun ls => u.eval ls == v.eval ls

theorem check_iff (u v : VLevel) : check u v = true ↔ u ≈ v := by
  rw [equiv_iff_bounded]
  simp only [check, List.all_eq_true, beq_iff_eq, mem_samples]
  simp only [and_imp]

theorem equiv_primrec : PrimrecRel (fun u v : VLevel => u ≈ v) := by
  have he : PrimrecRel (fun (ls : List Nat) (p : VLevel × VLevel) =>
      p.1.eval ls = p.2.eval ls) :=
    Primrec.eq.comp
      (LevelCoding.eval_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (LevelCoding.eval_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have hf := he.forall_mem_list.comp
    (samples_primrec.comp assignmentBound_primrec assignmentLength_primrec) Primrec.id
  apply hf.of_eq
  intro p
  simp only [mem_samples, and_imp]
  exact (equiv_iff_bounded p.1 p.2).symm

theorem check_primrec : Primrec₂ check := by
  have hp : PrimrecRel (fun u v => check u v = true) :=
    equiv_primrec.of_eq fun u v => (check_iff u v).symm
  simpa using hp.decide

theorem normalizer_check_primrec : Primrec₂ LevelDecision.check := by
  have hp : PrimrecRel (fun u v => LevelDecision.check u v = true) :=
    equiv_primrec.of_eq fun u v => (LevelDecision.check_iff u v).symm
  simpa using hp.decide

end VibeMath.Research.LevelSmallModel
