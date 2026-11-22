import Research.MutualHeaderGeneration

/-! Preserve constructor positions in the generated list of minor premises. -/

open Lean4Lean

namespace VibeMath.Research.MutualHeaders

/-- A source-list split determines a matching split of the generated minor list. -/
theorem minors_split {fs : List Indexed} (first rest : List Constructor) (c : Constructor)
    {types : List VExpr} (h : minors fs (first ++ c :: rest) = some types) :
    ∃ before A after, minors fs first = some before ∧ minor fs c = some A ∧
      minors fs rest = some after ∧ types = before ++ A :: after := by
  induction first generalizing types with
  | nil =>
    obtain ⟨A, hA, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨after, hafter, heq⟩ := Option.bind_eq_some_iff.mp htail
    cases heq
    exact ⟨[], A, after, rfl, hA, hafter, rfl⟩
  | cons d first ih =>
    obtain ⟨B, hB, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, hrest, heq⟩ := Option.bind_eq_some_iff.mp htail
    cases heq
    obtain ⟨before, A, after, hbefore, hA, hafter, rfl⟩ := ih hrest
    refine ⟨B :: before, A, after, ?_, hA, hafter, rfl⟩
    simp only [minors, hB, hbefore, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The exact plan and family selected while constructing one minor premise. -/
theorem minor_source {fs : List Indexed} {c : Constructor} {A : VExpr}
    (h : minor fs c = some A) :
    ∃ f p, fs[c.familyIndex]? = some f ∧ planFor fs c f = some p ∧
      A = p.minorType (FiniteConstructorPlans.motive (table fs) f.name) (c.term f fs.length) := by
  obtain ⟨f, hf, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, heq⟩ := Option.bind_eq_some_iff.mp htail
  cases heq
  exact ⟨f, p, hf, hp, rfl⟩

end VibeMath.Research.MutualHeaders
