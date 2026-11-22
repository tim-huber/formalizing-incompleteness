import Research.GeneratedPackage

/-! Exact lookups and composition for sequential generated header insertion. -/

open Lean4Lean

namespace VibeMath.Research.GeneratedPackage

/-- Every installed header retains its exact value after all later insertions. -/
theorem addHeaders_lookup {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : addHeaders env headers = some env') :
    ∀ entry ∈ headers, env'.constants entry.1 = some entry.2 := by
  induction headers generalizing env with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨next, inserted, remaining⟩ := Option.bind_eq_some_iff.mp h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (addHeaders_monotone remaining).constants (VEnv.addConst_self inserted)
    · exact ih remaining e he

/-- Header insertion can be split at any dependency boundary. -/
theorem addHeaders_append (env : VEnv) (first second : List (Lean.Name × VConstant)) :
    addHeaders env (first ++ second) =
      (addHeaders env first).bind (fun next => addHeaders next second) := by
  induction first generalizing env with
  | nil => rfl
  | cons entry rest ih => simp [addHeaders, ih, Option.bind_assoc]

/-- Sequential typing certificates compose at the same boundary. -/
theorem TypedHeaders.append {env middle final : VEnv}
    {first second : List (Lean.Name × VConstant)}
    (hfirst : TypedHeaders env first middle) (hsecond : TypedHeaders middle second final) :
    TypedHeaders env (first ++ second) final := by
  induction hfirst with
  | nil => exact hsecond
  | cons typed added rest ih => exact .cons typed added (ih hsecond)

/-- Headers independently well-formed in the starting environment remain so during insertion. -/
theorem addHeaders_typed {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (ht : ∀ entry ∈ headers, entry.2.WF env) (h : addHeaders env headers = some env') :
    TypedHeaders env headers env' := by
  induction headers generalizing env with
  | nil => cases h; exact .nil
  | cons entry headers ih =>
    obtain ⟨next, hnext, hrest⟩ := Option.bind_eq_some_iff.mp h
    exact .cons (ht entry (List.mem_cons_self ..)) hnext
      (ih (fun e he => (ht e (List.mem_cons_of_mem _ he)).mono (VEnv.addConst_le hnext)) hrest)

end VibeMath.Research.GeneratedPackage
