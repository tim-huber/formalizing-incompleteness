import Research.ListStateRecursion

/-! Exact positional certificates for a relation between two lists. Both lists
and the certificate list must end together; neither truncation nor padding is
accepted. The checker is primitive recursive whenever its element checker is. -/

namespace VibeMath.Research.PairedCertificates

variable {α β γ κ : Type}

/-- Check one certificate for each corresponding pair, retaining the ambient state. -/
def check (one : α → β → γ → κ → Bool) (a : α) : List β → List γ → List κ → Bool
  | [], ys, cs => decide (ys = [] ∧ cs = [])
  | x :: xs, y :: ys, c :: cs => one a x y c && check one a xs ys cs
  | _ :: _, _, _ => false

theorem sound {one : α → β → γ → κ → Bool} {a : α} {R : β → γ → Prop}
    (hs : ∀ x y c, one a x y c = true → R x y)
    {xs : List β} {ys : List γ} {cs : List κ} (h : check one a xs ys cs = true) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys cs with
  | nil =>
    have he : ys = [] ∧ cs = [] := of_decide_eq_true h
    rw [he.1]
    exact .nil
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      cases cs with
      | nil => cases h
      | cons c cs =>
        obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp h
        exact .cons (hs x y c hc) (ih hr)

theorem complete {one : α → β → γ → κ → Bool} {a : α} {R : β → γ → Prop}
    (hc : ∀ x y, R x y → ∃ c, one a x y c = true)
    {xs : List β} {ys : List γ} (h : List.Forall₂ R xs ys) :
    ∃ cs, check one a xs ys cs = true := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨c, hc⟩ := hc x y hxy
    obtain ⟨cs, hcs⟩ := ih
    exact ⟨c :: cs, by simp only [check, hc, hcs, Bool.and_self]⟩

private def enter (s : α × List γ × List κ) (_ : β) := (s.1, s.2.1.tail, s.2.2.tail)
private def finish (s : α × List γ × List κ) : Bool := decide (s.2.1 = [] ∧ s.2.2 = [])
private def join (one : α → β → γ → κ → Bool)
    (s : α × List γ × List κ) (x : β) (rest : Bool) : Bool :=
  match s.2.1.head?, s.2.2.head? with
  | some y, some c => one s.1 x y c && rest
  | _, _ => false

theorem check_primrec [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable κ]
    (one : α → β → γ → κ → Bool)
    (ho : Primrec (fun p : α × β × γ × κ => one p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Primrec (fun p : α × List β × List γ × List κ => check one p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have he : Primrec₂ (enter (α := α) (β := β) (γ := γ) (κ := κ)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.list_tail.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.list_tail.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hb : Primrec (finish (α := α) (γ := γ) (κ := κ)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])).and
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))).decide
  have hj : Primrec (fun p : (α × List γ × List κ) × β × Bool => join one p.1 p.2.1 p.2.2) := by
    have ha : Primrec (fun p : (((α × List γ × List κ) × β × Bool) × γ) × κ =>
        (p.1.1.1.1, p.1.1.2.1, p.1.2, p.2)) :=
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    have hi := Primrec.option_casesOn
      (Primrec.list_head?.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.const false)
      (Primrec.and.comp (ho.comp ha)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂
    have hh := Primrec.option_casesOn
      (Primrec.list_head?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const false) hi.to₂
    apply hh.of_eq
    intro p
    unfold join
    dsimp only
    cases p.1.2.1.head? <;> cases p.1.2.2.head? <;> rfl
  have hh := ListStateRecursion.run_primrec (enter (β := β)) finish (join one) he hb hj
  have ha : Primrec (fun p : α × List β × List γ × List κ => (p.1, p.2.2.1, p.2.2.2)) :=
    Primrec.fst.pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  apply (hh.comp (Primrec.fst.comp Primrec.snd) ha).of_eq
  rintro ⟨a, xs, ys, cs⟩
  induction xs generalizing ys cs with
  | nil => rfl
  | cons x xs ih =>
    cases ys <;> cases cs <;>
      simp only [ListStateRecursion.run, enter, join, List.head?_nil, List.head?_cons,
        List.tail_cons, check, ih]

end VibeMath.Research.PairedCertificates
