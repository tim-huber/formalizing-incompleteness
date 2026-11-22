import Foundation.Vorspiel.Computability.Primrec

/-! Primitive recursion over lists with a changing state on recursive descent.
The executable implementation records the states in a forward fold and then
rebuilds the result in a backward fold. This supports binder-sensitive generators
without encoding functions or assuming that structural recursion is effective.
-/

namespace VibeMath.Research.ListStateRecursion

variable {β σ τ : Type*}

/-- Recurse down a list, update the state before descent, then combine on return. -/
def run (enter : σ → β → σ) (base : σ → τ) (join : σ → β → τ → τ) : List β → σ → τ
  | [], s => base s
  | b :: bs, s => join s b (run enter base join bs (enter s b))

/-- Store each state and element while traversing the input once. -/
def push (enter : σ → β → σ) (state : σ × List (σ × β)) (b : β) : σ × List (σ × β) :=
  (enter state.1 b, (state.1, b) :: state.2)

/-- Rebuild the output from the reversed stack of states and elements. -/
def finish (join : σ → β → τ → τ) (frames : List (σ × β)) (value : τ) : τ :=
  frames.foldl (fun result frame => join frame.1 frame.2 result) value

theorem fold_correct (enter : σ → β → σ) (base : σ → τ) (join : σ → β → τ → τ)
    (bs : List β) (s : σ) (frames : List (σ × β)) :
    let final := bs.foldl (push enter) (s, frames)
    finish join final.2 (base final.1) = finish join frames (run enter base join bs s) := by
  induction bs generalizing s frames with
  | nil => rfl
  | cons b bs ih =>
    simpa only [List.foldl_cons, push, run, finish] using
      ih (enter s b) ((s, b) :: frames)

/-- The changing-state structural recursion is primitive recursive whenever
its entry, base, and return operations are primitive recursive. -/
theorem run_primrec [Primcodable β] [Primcodable σ] [Primcodable τ]
    (enter : σ → β → σ) (base : σ → τ) (join : σ → β → τ → τ)
    (he : Primrec₂ enter) (hb : Primrec base)
    (hj : Primrec (fun p : σ × β × τ => join p.1 p.2.1 p.2.2)) :
    Primrec₂ (run enter base join) := by
  have hp : Primrec₂ (fun (_ : List β × σ) (p : (σ × List (σ × β)) × β) =>
      push enter p.1 p.2) := by
    unfold push
    exact (he.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.list_cons.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hf := Primrec.list_foldl Primrec.fst
    (Primrec.snd.pair (Primrec.const ([] : List (σ × β)))) hp
  have hr : Primrec₂ (fun (_ : List β × σ) (p : τ × (σ × β)) =>
      join p.2.1 p.2.2 p.1) :=
    hj.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.list_foldl (Primrec.snd.comp hf) (hb.comp (Primrec.fst.comp hf)) hr).of_eq
    (fun p => fold_correct enter base join p.1 p.2 [])

/-- The return operation may also inspect the unprocessed suffix of the input. -/
def runWithTail (enter : σ → β → σ) (base : σ → τ)
    (join : σ → β → List β → τ → τ) : List β → σ → τ
  | [], s => base s
  | b :: bs, s => join s b bs (runWithTail enter base join bs (enter s b))

theorem runWithTail_primrec [Primcodable β] [Primcodable σ] [Primcodable τ]
    (enter : σ → β → σ) (base : σ → τ) (join : σ → β → List β → τ → τ)
    (he : Primrec₂ enter) (hb : Primrec base)
    (hj : Primrec (fun p : σ × β × List β × τ => join p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Primrec₂ (runWithTail enter base join) := by
  let enter' (s : σ × List β) (b : β) := (enter s.1 b, s.2.tail)
  let join' (s : σ × List β) (b : β) (r : τ) := join s.1 b s.2.tail r
  have he' : Primrec₂ enter' :=
    (he.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
      (Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst))
  have hj' : Primrec (fun p : (σ × List β) × β × τ => join' p.1 p.2.1 p.2.2) :=
    hj.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.snd))))
  have h := run_primrec enter' (fun s => base s.1) join' he' (hb.comp Primrec.fst) hj'
  apply (h.comp Primrec.fst (Primrec.snd.pair Primrec.fst)).to₂.of_eq
  intro bs s
  induction bs generalizing s <;> simp only [run, runWithTail, enter', join', List.tail_cons, *]

end VibeMath.Research.ListStateRecursion
