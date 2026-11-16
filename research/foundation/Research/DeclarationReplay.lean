import Research.SafeAdmission

/-!
Replay checked definitions and opaque declarations over a larger environment
when their new names remain fresh. Each body is still checked before its name
is added. Freshness of later declarations is derived from the original history.
-/

open Lean4Lean

namespace VibeMath.Research.DeclarationReplay

/-- Ordinary body-checked declarations, after privileged primitives are installed. -/
def Regular : VDecl → Prop
  | .def _ | .opaque _ | .example _ => True
  | _ => False

/-- The singleton name introduced by a definition or opaque declaration; other declaration kinds
contribute nothing to this replay helper. -/
def introduced : VDecl → List Lean.Name
  | .def ci | .opaque ci => [ci.name]
  | _ => []

/-- Concatenate the introduced definition/opaque names in declaration order. -/
def newNames (ds : List VDecl) : List Lean.Name := ds.flatMap introduced

private theorem addConst_fresh {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') : env.constants n = none := by
  unfold VEnv.addConst at h
  cases hn : env.constants n <;> simp_all

private theorem addConst_unchanged {env env' : VEnv} {n q : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') (hn : q ≠ n) : env'.constants q = env.constants q := by
  have hf := addConst_fresh h
  unfold VEnv.addConst at h
  rw [hf] at h
  cases h
  simp [Ne.symm hn]

private theorem addConst_replay {env env' larger : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') (le : env ≤ larger) (hf : larger.constants n = none) :
    ∃ larger', larger.addConst n ci = some larger' ∧ env' ≤ larger' := by
  have hs := addConst_fresh h
  unfold VEnv.addConst at h
  rw [hs] at h
  cases h
  refine ⟨{ larger with constants := fun q => if n = q then some ci else larger.constants q }, ?_, ?_⟩
  · simp [VEnv.addConst, hf]
  · constructor
    · intro q value hq
      by_cases he : n = q
      · simpa [he] using hq
      · exact (by simpa [he] using le.constants (by simpa [he] using hq))
    · exact le.defeqs

private theorem addDefEq_mono {env larger : VEnv} (h : env ≤ larger) (df : VDefEq) :
    env.addDefEq df ≤ larger.addDefEq df :=
  ⟨h.constants, fun hd => hd.elim Or.inl (Or.inr ∘ h.defeqs)⟩

private theorem fresh_back {env larger : VEnv} (h : env ≤ larger) {n : Lean.Name}
    (hn : larger.constants n = none) : env.constants n = none := by
  cases he : env.constants n with
  | none => rfl
  | some ci => have := h.constants he; simp [hn] at this

theorem step_fresh {env env' : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env')
    (regular : Regular d) : ∀ n ∈ introduced d, env.constants n = none := by
  cases h with
  | definition _ _ ha | admitOpaque _ _ ha =>
    intro n hn
    have he : n = _ := List.mem_singleton.mp hn
    subst n
    exact addConst_fresh ha
  | checkExample => simp [introduced]
  | admitAxiom | quotient => cases regular

theorem step_present {env env' : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env')
    (regular : Regular d) : ∀ n ∈ introduced d, env'.contains n := by
  cases h with
  | definition _ _ ha | admitOpaque _ _ ha =>
    intro n hn
    have he : n = _ := List.mem_singleton.mp hn
    subst n
    exact ⟨_, by simpa only [VEnv.addDefEq] using (VEnv.addConst_self ha)⟩
  | checkExample => simp [introduced]
  | admitAxiom | quotient => cases regular

theorem step_unchanged {env env' : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env')
    (regular : Regular d) {n : Lean.Name} (hn : n ∉ introduced d) :
    env'.constants n = env.constants n := by
  cases h with
  | definition _ _ ha | admitOpaque _ _ ha =>
    simpa only [VEnv.addDefEq] using
      (addConst_unchanged ha (by simpa [introduced] using hn))
  | checkExample => rfl
  | admitAxiom | quotient => cases regular

theorem step_replay {env env' larger : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env')
    (regular : Regular d) (le : env ≤ larger)
    (fresh : ∀ n ∈ introduced d, larger.constants n = none) :
    ∃ larger', SafeAdmission.Step larger d larger' ∧ env' ≤ larger' := by
  cases h with
  | definition ht hv ha =>
    obtain ⟨larger', ha', le'⟩ := addConst_replay ha le (fresh _ (by simp [introduced]))
    obtain ⟨u, ht⟩ := ht
    exact ⟨_, .definition ⟨u, ht.mono le⟩ (hv.mono le) ha', addDefEq_mono le' _⟩
  | admitOpaque ht hv ha =>
    obtain ⟨larger', ha', le'⟩ := addConst_replay ha le (fresh _ (by simp [introduced]))
    obtain ⟨u, ht⟩ := ht
    exact ⟨larger', .admitOpaque ⟨u, ht.mono le⟩ (hv.mono le) ha', le'⟩
  | checkExample ht hv =>
    obtain ⟨u, ht⟩ := ht
    exact ⟨larger, .checkExample ⟨u, ht.mono le⟩ (hv.mono le), le⟩
  | admitAxiom | quotient => cases regular

theorem history_fresh {env env' : VEnv} {ds : List VDecl} (h : SafeAdmission.History env ds env')
    (regular : ∀ d ∈ ds, Regular d) : ∀ n ∈ newNames ds, env.constants n = none := by
  induction h with
  | nil => simp [newNames]
  | cons hs _ ih =>
    have hr := regular _ (List.mem_cons_self ..)
    have hrest := ih (fun d hd => regular d (List.mem_cons_of_mem _ hd))
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact step_fresh hs hr n hn
    · exact fresh_back hs.monotone (hrest n hn)

theorem history_replay {env env' larger : VEnv} {ds : List VDecl}
    (h : SafeAdmission.History env ds env') (regular : ∀ d ∈ ds, Regular d)
    (le : env ≤ larger) (fresh : ∀ n ∈ newNames ds, larger.constants n = none) :
    ∃ larger', SafeAdmission.History larger ds larger' ∧ env' ≤ larger' := by
  induction h generalizing larger with
  | nil => exact ⟨larger, .nil, le⟩
  | @cons source oldMiddle final d ds hs hrest ih =>
    have hr := regular _ (List.mem_cons_self ..)
    have hrr := fun d hd => regular d (List.mem_cons_of_mem _ hd)
    obtain ⟨middle, hs', le'⟩ := step_replay hs hr le
      (fun n hn => fresh n (List.mem_append_left _ hn))
    have fresh' : ∀ n ∈ newNames ds, middle.constants n = none := by
      intro n hn
      have hnot : n ∉ introduced d := by
        intro hm
        obtain ⟨ci, hc⟩ := step_present hs hr n hm
        have hf := history_fresh hrest hrr n hn
        simp [hf] at hc
      rw [step_unchanged hs' hr hnot]
      exact fresh n (List.mem_append_right _ hn)
    obtain ⟨final, hh, hle⟩ := ih hrr le' fresh'
    exact ⟨final, .cons hs' hh, hle⟩

theorem append {env middle final : VEnv} {ds es : List VDecl}
    (hd : SafeAdmission.History env ds middle) (he : SafeAdmission.History middle es final) :
    SafeAdmission.History env (ds ++ es) final := by
  induction hd with
  | nil => exact he
  | cons hs _ ih => exact .cons hs (ih he)

end VibeMath.Research.DeclarationReplay
