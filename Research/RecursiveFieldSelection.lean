import Research.RecursiveFieldParser

/-! Select the actual indexed family of every normalized recursive field.
Independent fields are distinguished from failures. A recursive result carries
the selected declared interface and the complete extracted argument telescope;
parameter mismatch, wrong universes, wrong arity, and negative occurrences fail.
-/

open Lean4Lean

namespace VibeMath.Research.RecursiveFieldSelection

open RecursiveFieldParser RecursiveArguments StrictPositivity

/-- A recursive field together with the declared family it actually targets. -/
structure Selected where
  /-- The matched interface from the mutual block. -/
  family : Family
  /-- All function domains and index expressions extracted from the field. -/
  argument : Argument

/-- Choose the first exact interface match in declaration order. -/
def select : List Family → View → Option Selected
  | [], _ => none
  | f :: fs, v => if matchesFamily f v then some ⟨f, RecursiveFieldParser.argument f v⟩
      else select fs v

/-- A selected interface is declared, reconstructs the field exactly, and has the right arity. -/
def Selected.Correct (fs : List Family) (e : VExpr) (s : Selected) : Prop :=
  s.family ∈ fs ∧ s.argument.type s.family.expr = e ∧
    s.argument.indices.length = s.family.numIndices

theorem select_sound {fs : List Family} {v : View} {s : Selected}
    (h : select fs v = some s) : s.Correct fs v.expr := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    unfold select at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self .., matches_sound ‹_›⟩
    · obtain ⟨hm, ht⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, ht⟩

/-- Selection succeeds whenever at least one declared interface matches. -/
theorem select_complete {fs : List Family} {v : View}
    (h : ∃ f ∈ fs, matchesFamily f v = true) : ∃ s, select fs v = some s := by
  induction fs with
  | nil => simp at h
  | cons f fs ih =>
    simp only [select]
    split
    · exact ⟨_, rfl⟩
    · apply ih
      obtain ⟨g, hg, hm⟩ := h
      rcases List.mem_cons.mp hg with rfl | hg
      · contradiction
      · exact ⟨g, hg, hm⟩

/-- Successful selection necessarily came from an exact interface match. -/
theorem select_matched {fs : List Family} {v : View} {s : Selected}
    (h : select fs v = some s) : ∃ f ∈ fs, matchesFamily f v = true := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    unfold select at h
    split at h
    · exact ⟨f, List.mem_cons_self .., ‹_›⟩
    · obtain ⟨g, hg, hm⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hm⟩

/-- `some none` is independent; `some (some s)` is recursive; `none` is rejection. -/
def classify (names : List Lean.Name) (fs : List Family) (e : VExpr) : Option (Option Selected) :=
  if free names e then some none
  else if check names e then
    (view e).bind fun v => (select fs v).map some
  else none

/-- The exact syntactic guarantee supplied by field classification. -/
inductive Classified (names : List Lean.Name) (fs : List Family) (e : VExpr) :
    Option Selected → Prop where
  | independent : free names e = true → Classified names fs e none
  | recursive {s : Selected} : s.Correct fs e → Positive names e →
    free names e = false → Classified names fs e (some s)

/-- Classification cannot omit a recursive occurrence or invent a recursive field. -/
theorem classify_sound {names : List Lean.Name} {fs : List Family} {e : VExpr}
    {result : Option Selected} (h : classify names fs e = some result) :
    Classified names fs e result := by
  unfold classify at h
  split at h
  · cases h
    exact .independent ‹_›
  · rename_i hf
    split at h
    · rename_i hp
      obtain ⟨v, hv, hmap⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hmap
      exact .recursive (by simpa only [view_sound hv] using select_sound hs)
        (check_sound names e hp) (Bool.eq_false_iff.mpr hf)
    · cases h

/-- The explicit coverage criterion: independent syntax, or positive syntax whose
extracted target matches a declared family with its shared parameters and arity. -/
def Covered (names : List Lean.Name) (fs : List Family) (e : VExpr) : Prop :=
  free names e = true ∨ check names e = true ∧
    ∃ v, view e = some v ∧ ∃ f ∈ fs, matchesFamily f v = true

/-- Every field satisfying the stated normalized coverage criterion is classified. -/
theorem classify_complete {names : List Lean.Name} {fs : List Family} {e : VExpr}
    (h : Covered names fs e) : ∃ result, classify names fs e = some result := by
  rcases h with hf | ⟨hp, v, hv, hm⟩
  · exact ⟨none, by simp [classify, hf]⟩
  · cases hf : free names e with
    | true => exact ⟨none, by simp [classify, hf]⟩
    | false =>
      obtain ⟨s, hs⟩ := select_complete hm
      exact ⟨some s, by simp [classify, hf, hp, hv, hs]⟩

/-- Classification succeeds exactly for its documented syntactic coverage criterion. -/
theorem classify_iff (names : List Lean.Name) (fs : List Family) (e : VExpr) :
    (∃ result, classify names fs e = some result) ↔ Covered names fs e := by
  refine ⟨?_, classify_complete⟩
  rintro ⟨result, h⟩
  unfold classify at h
  split at h
  · exact Or.inl ‹_›
  · split at h
    · rename_i hp
      obtain ⟨v, hv, hs⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, _⟩ := Option.map_eq_some_iff.mp hs
      exact Or.inr ⟨hp, v, hv, select_matched hs⟩
    · cases h

end VibeMath.Research.RecursiveFieldSelection
