import Research.SafeAdmission
import Research.GeneratedPackage

/-!
Replay checked definitions, opaque declarations, and generated inductive schemas over a larger environment
when their new names remain fresh. Each body is still checked before its name
is added. Freshness of later declarations is derived from the original history.
-/

open Lean4Lean

namespace VibeMath.Research.DeclarationReplay

/-- Replayable body-checked declarations and restricted inductives, after privileged primitives. -/
def Regular : VDecl → Prop
  | .def _ | .opaque _ | .example _ | .induct _ => True
  | _ => False

/-- The names reserved by a declaration, including an inductive type, its
constructors, and its generated recursor. -/
def introduced : VDecl → List Lean.Name
  | .def ci | .opaque ci => [ci.name]
  | .induct d => d.types.flatMap (fun t => t.name :: (t.ctors.map VConstVal.name ++
      [.str t.name "rec"]))
  | _ => []

/-- Concatenate introduced names in declaration order. -/
def newNames (ds : List VDecl) : List Lean.Name := ds.flatMap introduced

open GeneratedPackage

private theorem wrapper_fresh {env env' : VEnv} {n : WrapperAdmission.Names}
    (h : WrapperAdmission.add env n = some env') :
    ∀ q ∈ [n.typeName, n.ctorName, n.recName], env.constants q = none := by
  rw [WrapperAdmission.add_eq_package] at h
  simpa [WrapperAdmission.package] using GeneratedPackage.fresh h

private theorem wrapper_present {env env' : VEnv} {n : WrapperAdmission.Names}
    (h : WrapperAdmission.add env n = some env') :
    ∀ q ∈ [n.typeName, n.ctorName, n.recName], env'.contains q := by
  rw [WrapperAdmission.add_eq_package] at h
  simpa [WrapperAdmission.package] using GeneratedPackage.present h

private theorem wrapper_unchanged {env env' : VEnv} {n : WrapperAdmission.Names}
    (h : WrapperAdmission.add env n = some env') {q : Lean.Name}
    (hq : q ∉ [n.typeName, n.ctorName, n.recName]) : env'.constants q = env.constants q := by
  rw [WrapperAdmission.add_eq_package] at h
  exact GeneratedPackage.unchanged h (by simpa [WrapperAdmission.package] using hq)

private theorem wrapper_replay {env env' larger : VEnv} {n : WrapperAdmission.Names}
    (h : WrapperAdmission.add env n = some env') (le : env ≤ larger)
    (fresh : ∀ q ∈ [n.typeName, n.ctorName, n.recName], larger.constants q = none) :
    ∃ larger', WrapperAdmission.add larger n = some larger' ∧ env' ≤ larger' := by
  rw [WrapperAdmission.add_eq_package] at h
  obtain ⟨larger', added, le'⟩ := GeneratedPackage.replay h le
    (by simpa [WrapperAdmission.package] using fresh)
  exact ⟨larger', (WrapperAdmission.add_eq_package larger n).trans added, le'⟩

theorem step_fresh {env env' : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env')
    (regular : Regular d) : ∀ n ∈ introduced d, env.constants n = none := by
  cases h with
  | definition _ _ ha | admitOpaque _ _ ha =>
    intro n hn
    have he : n = _ := List.mem_singleton.mp hn
    subst n
    exact addConst_fresh ha
  | wrapper ha => simpa [introduced, WrapperAdmission.declaration, WrapperAdmission.Names.recName] using wrapper_fresh ha
  | unary ha =>
    rw [UnaryInductiveAdmission.add_eq_package] at ha
    simpa [introduced, UnaryInductiveAdmission.declaration, UnaryInductiveAdmission.package,
      UnaryInductiveAdmission.Names.recName] using GeneratedPackage.fresh ha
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
  | wrapper ha => simpa [introduced, WrapperAdmission.declaration, WrapperAdmission.Names.recName] using wrapper_present ha
  | unary ha =>
    rw [UnaryInductiveAdmission.add_eq_package] at ha
    simpa [introduced, UnaryInductiveAdmission.declaration, UnaryInductiveAdmission.package,
      UnaryInductiveAdmission.Names.recName] using GeneratedPackage.present ha
  | checkExample => simp [introduced]
  | admitAxiom | quotient => cases regular

theorem step_unchanged {env env' : VEnv} {d : VDecl} (h : SafeAdmission.Step env d env')
    (regular : Regular d) {n : Lean.Name} (hn : n ∉ introduced d) :
    env'.constants n = env.constants n := by
  cases h with
  | definition _ _ ha | admitOpaque _ _ ha =>
    simpa only [VEnv.addDefEq] using
      (addConst_unchanged ha (by simpa [introduced] using hn))
  | wrapper ha =>
    exact wrapper_unchanged ha (by simpa [introduced, WrapperAdmission.declaration, WrapperAdmission.Names.recName] using hn)
  | unary ha =>
    rw [UnaryInductiveAdmission.add_eq_package] at ha
    exact GeneratedPackage.unchanged ha (by simpa [introduced,
      UnaryInductiveAdmission.declaration, UnaryInductiveAdmission.package,
      UnaryInductiveAdmission.Names.recName] using hn)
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
  | wrapper ha =>
    obtain ⟨larger', added, le'⟩ := wrapper_replay ha le
      (by simpa [introduced, WrapperAdmission.declaration, WrapperAdmission.Names.recName] using fresh)
    exact ⟨larger', .wrapper added, le'⟩
  | unary ha =>
    rw [UnaryInductiveAdmission.add_eq_package] at ha
    obtain ⟨larger', added, le'⟩ := GeneratedPackage.replay ha le
      (by simpa [introduced, UnaryInductiveAdmission.declaration,
        UnaryInductiveAdmission.package, UnaryInductiveAdmission.Names.recName] using fresh)
    exact ⟨larger', .unary ((UnaryInductiveAdmission.add_eq_package _ _).trans added), le'⟩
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
