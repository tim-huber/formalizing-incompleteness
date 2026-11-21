import Lean4Lean.Theory.Typing.Lemmas

/-!
# Sequential insertion of generated declaration packages

An inductive generator produces an ordered list of constant headers followed by
computation equations. This module handles their common environment mechanics.
It does not make arbitrary packages admissible: a declaration rule must still
recognize a supported schema and prove the generated headers and equations typed.
-/

open Lean4Lean

namespace VibeMath.Research.GeneratedPackage

theorem addConst_fresh {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') : env.constants n = none := by
  unfold VEnv.addConst at h
  cases hn : env.constants n <;> simp_all

theorem addConst_unchanged {env env' : VEnv} {n q : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') (hn : q ≠ n) : env'.constants q = env.constants q := by
  have hf := addConst_fresh h
  unfold VEnv.addConst at h
  rw [hf] at h
  cases h
  simp [Ne.symm hn]

theorem addConst_replay {env env' larger : VEnv} {n : Lean.Name} {ci : VConstant}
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

theorem addDefEq_mono {env larger : VEnv} (h : env ≤ larger) (df : VDefEq) :
    env.addDefEq df ≤ larger.addDefEq df :=
  ⟨h.constants, fun hd => hd.elim Or.inl (Or.inr ∘ h.defeqs)⟩

theorem fresh_back {env larger : VEnv} (h : env ≤ larger) {n : Lean.Name}
    (hn : larger.constants n = none) : env.constants n = none := by
  cases he : env.constants n with
  | none => rfl
  | some ci => have := h.constants he; simp [hn] at this

/-- Generated headers in dependency order, followed by computation equations. -/
structure Package where
  /-- Each header is inserted after all earlier headers, with a fresh-name check. -/
  headers : List (Lean.Name × VConstant)
  /-- Equations are inserted only after every header is available. -/
  equations : List VDefEq

/-- Insert headers from left to right, rejecting any occupied name. -/
def addHeaders (env : VEnv) : List (Lean.Name × VConstant) → Option VEnv
  | [] => some env
  | (name, header) :: rest => (env.addConst name header).bind (fun next => addHeaders next rest)

/-- Insert the computation equations in order. -/
def addEquations (env : VEnv) : List VDefEq → VEnv
  | [] => env
  | eq :: rest => addEquations (env.addDefEq eq) rest

/-- Install a generated package after checking freshness of every header. -/
def add (env : VEnv) (p : Package) : Option VEnv :=
  (addHeaders env p.headers).map (fun next => addEquations next p.equations)

theorem addHeaders_monotone {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : addHeaders env headers = some env') : env ≤ env' := by
  induction headers generalizing env with
  | nil => cases h; exact .rfl
  | cons entry rest ih =>
    obtain ⟨next, inserted, hrest⟩ := Option.bind_eq_some_iff.mp h
    exact VEnv.LE.trans (VEnv.addConst_le inserted) (ih hrest)

theorem addEquations_monotone (env : VEnv) (equations : List VDefEq) :
    env ≤ addEquations env equations := by
  induction equations generalizing env with
  | nil => exact .rfl
  | cons eq rest ih => exact VEnv.LE.trans VEnv.addDefEq_le (ih _)

/-- Installing a package never removes an earlier constant or equation. -/
theorem monotone {env env' : VEnv} {p : Package} (h : add env p = some env') : env ≤ env' := by
  obtain ⟨next, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  exact VEnv.LE.trans (addHeaders_monotone inserted) (addEquations_monotone _ _)

/-- Every reserved name was absent before a successful header update. -/
theorem addHeaders_fresh {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : addHeaders env headers = some env') :
    ∀ n ∈ headers.map Prod.fst, env.constants n = none := by
  induction headers generalizing env with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨next, inserted, remaining⟩ := Option.bind_eq_some_iff.mp h
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact addConst_fresh inserted
    · exact fresh_back (VEnv.addConst_le inserted) (ih remaining n hn)

/-- Every reserved name is present after a successful header update. -/
theorem addHeaders_present {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : addHeaders env headers = some env') :
    ∀ n ∈ headers.map Prod.fst, env'.contains n := by
  induction headers generalizing env with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨next, inserted, remaining⟩ := Option.bind_eq_some_iff.mp h
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨_, (addHeaders_monotone remaining).constants (VEnv.addConst_self inserted)⟩
    · exact ih remaining n hn

/-- Names outside the package retain their exact original lookup results. -/
theorem addHeaders_unchanged {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : addHeaders env headers = some env') {n : Lean.Name}
    (hn : n ∉ headers.map Prod.fst) : env'.constants n = env.constants n := by
  induction headers generalizing env with
  | nil => cases h; rfl
  | cons entry rest ih =>
    obtain ⟨next, inserted, remaining⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    exact (ih remaining hn.2).trans (addConst_unchanged inserted hn.1)

@[simp] theorem addEquations_constants (env : VEnv) (equations : List VDefEq) :
    (addEquations env equations).constants = env.constants := by
  induction equations generalizing env with
  | nil => rfl
  | cons eq rest ih => exact ih _

/-- Header insertion can be replayed over a larger environment when every
reserved name is still fresh. The original header dependencies are retained. -/
theorem addHeaders_replay {env env' larger : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : addHeaders env headers = some env') (le : env ≤ larger)
    (fresh : ∀ n ∈ headers.map Prod.fst, larger.constants n = none) :
    ∃ larger', addHeaders larger headers = some larger' ∧ env' ≤ larger' := by
  induction headers generalizing env larger with
  | nil => cases h; exact ⟨larger, rfl, le⟩
  | cons entry rest ih =>
    obtain ⟨next, inserted, remaining⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨middle, added, le'⟩ := addConst_replay inserted le (fresh _ (by simp))
    have hf : ∀ n ∈ rest.map Prod.fst, middle.constants n = none := by
      intro n hn
      have hne : n ≠ entry.1 := by
        intro he
        have old := addHeaders_fresh remaining n hn
        have present := VEnv.addConst_self inserted
        rw [he] at old
        simp [old] at present
      rw [addConst_unchanged added hne]
      exact fresh n (List.mem_cons_of_mem _ hn)
    obtain ⟨final, restAdded, leFinal⟩ := ih remaining le' hf
    exact ⟨final, by simp [addHeaders, added, restAdded], leFinal⟩

theorem addEquations_mono {env larger : VEnv} (le : env ≤ larger) (equations : List VDefEq) :
    addEquations env equations ≤ addEquations larger equations := by
  induction equations generalizing env larger with
  | nil => exact le
  | cons eq rest ih => exact ih (addDefEq_mono le eq)

/-- The whole package can be replayed without replacing any existing declaration. -/
theorem replay {env env' larger : VEnv} {p : Package} (h : add env p = some env')
    (le : env ≤ larger) (fresh : ∀ n ∈ p.headers.map Prod.fst, larger.constants n = none) :
    ∃ larger', add larger p = some larger' ∧ env' ≤ larger' := by
  obtain ⟨next, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨middle, added, le'⟩ := addHeaders_replay inserted le fresh
  exact ⟨_, by simp [add, added], addEquations_mono le' _⟩

/-- All names in a successfully installed package were initially absent. -/
theorem fresh {env env' : VEnv} {p : Package} (h : add env p = some env') :
    ∀ n ∈ p.headers.map Prod.fst, env.constants n = none := by
  obtain ⟨next, inserted, _⟩ := Option.map_eq_some_iff.mp h
  exact addHeaders_fresh inserted

/-- All names reserved by the package are installed in its resulting environment. -/
theorem present {env env' : VEnv} {p : Package} (h : add env p = some env') :
    ∀ n ∈ p.headers.map Prod.fst, env'.contains n := by
  obtain ⟨next, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  intro n hn
  obtain ⟨ci, hc⟩ := addHeaders_present inserted n hn
  exact ⟨ci, by simpa using hc⟩

/-- Lookups outside the package's reserved names are unchanged. -/
theorem unchanged {env env' : VEnv} {p : Package} (h : add env p = some env')
    {n : Lean.Name} (hn : n ∉ p.headers.map Prod.fst) :
    env'.constants n = env.constants n := by
  obtain ⟨next, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa using addHeaders_unchanged inserted hn

/-- Header typing is checked in the environment available at that point, so later
headers may depend on earlier ones without any circular checking assumption. -/
inductive TypedHeaders : VEnv → List (Lean.Name × VConstant) → VEnv → Prop where
  | nil {env : VEnv} : TypedHeaders env [] env
  | cons {env next final : VEnv} {name : Lean.Name} {ci : VConstant}
      {rest : List (Lean.Name × VConstant)} :
    ci.WF env → env.addConst name ci = some next → TypedHeaders next rest final →
    TypedHeaders env ((name, ci) :: rest) final

/-- A sequence of typed fresh headers realizes the executable update exactly. -/
theorem TypedHeaders.add {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : TypedHeaders env headers env') : addHeaders env headers = some env' := by
  induction h with
  | nil => rfl
  | cons _ inserted _ ih => simp [addHeaders, inserted, ih]

/-- Sequentially checked headers preserve environment ordering. -/
theorem TypedHeaders.ordered {env env' : VEnv} {headers : List (Lean.Name × VConstant)}
    (h : TypedHeaders env headers env') (henv : env.Ordered) : env'.Ordered := by
  induction h with
  | nil => exact henv
  | cons typed inserted _ ih => exact ih (.const henv typed inserted)

/-- Equations typed after the header phase remain typed as earlier equations are added. -/
theorem addEquations_ordered {env : VEnv} (henv : env.Ordered) (equations : List VDefEq)
    (typed : ∀ eq ∈ equations, eq.WF env) : (addEquations env equations).Ordered := by
  induction equations generalizing env with
  | nil => exact henv
  | cons eq rest ih =>
    apply ih (.defeq henv (typed _ (List.mem_cons_self ..)))
    intro other hm
    exact (typed other (List.mem_cons_of_mem _ hm)).mono VEnv.addDefEq_le

end VibeMath.Research.GeneratedPackage
