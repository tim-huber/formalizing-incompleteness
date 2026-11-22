import Research.DependentConstructorPlans
import Research.RecursiveParserLifting

/-! Trace each generated recursive call back to its declared family interface.
Shared parameters are transported through the exact number of constructor fields.
-/

open Lean4Lean

namespace VibeMath.Research.DependentConstructorPlans

open RecursiveFieldParser RecursiveFieldSelection DependentMinors

theorem underField_expr (f : Family) : (underField f).expr = f.expr.lift := by
  simp only [underField, Family.expr, apply_lift, VExpr.lift, VExpr.liftN]

/-- A selected recursive field retains its original family after all fields are bound. -/
theorem FieldsChecked.origin {names : List Lean.Name} {fs : List Family} {ds : List VExpr}
    {rs : List (Option Selected)} (h : FieldsChecked names fs ds rs)
    {n : Nat} {s : Selected} (ho : Occurs rs n s) :
    ∃ f ∈ fs, s.family.name = f.name ∧ s.family.expr.liftN (n + 1) = f.expr.liftN ds.length := by
  induction h generalizing n s with
  | nil => cases ho
  | @cons fs A ds r rs hr ht ih =>
    cases ho with
    | here =>
      cases hr with
      | recursive hc _ _ =>
        exact ⟨s.family, hc.1, rfl, by rw [ht.length]; rfl⟩
    | there ho =>
      obtain ⟨g, hg, hn, heq⟩ := ih ho
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      refine ⟨f, hf, hn, ?_⟩
      simpa only [underField_expr, VExpr.lift, VExpr.liftN_liftN,
        List.length_cons, Nat.add_comm 1] using heq

/-- The call's family, motive, and recursor all come from the same declared interface. -/
theorem calls_origin {names : List Lean.Name} {fs : List Family} {ds : List VExpr}
    {rs : List (Option Selected)} (h : FieldsChecked names fs ds rs)
    (motive recursor : Lean.Name → VExpr) {c : Call}
    (hc : c ∈ calls motive recursor ds.length rs) :
    ∃ f ∈ fs, c.family = f.expr.liftN ds.length ∧
      c.motive = (motive f.name).liftN ds.length ∧
      c.recursor = (recursor f.name).liftN ds.length := by
  obtain ⟨n, s, ho, rfl⟩ := (mem_calls motive recursor ds.length rs c).mp hc
  obtain ⟨f, hf, hn, heq⟩ := h.origin ho
  exact ⟨f, hf, heq, by simp only [makeCall, hn], by simp only [makeCall, hn]⟩

/-- Every parsed plan's call selects a declared source family with the correct shared parameters. -/
theorem generated_calls_origin {names : List Lean.Name} {fs : List Family} {target : Family}
    {motive recursor : Lean.Name → VExpr} {type : VExpr} {p : Plan}
    (h : generate names fs target motive recursor type = some p) {c : Call} (hc : c ∈ p.calls) :
    ∃ f ∈ fs, c.family = f.expr.liftN p.domains.length ∧
      c.motive = (motive f.name).liftN p.domains.length ∧
      c.recursor = (recursor f.name).liftN p.domains.length := by
  obtain ⟨_, _, rs, hs, heq⟩ := generate_sound h
  exact calls_origin hs motive recursor (heq ▸ hc)

end VibeMath.Research.DependentConstructorPlans
