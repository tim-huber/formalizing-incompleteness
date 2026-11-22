import Research.RecursiveFieldSelection
import Research.RecursiveArgumentLifting
import Research.DependentMinors

/-! Derive complete constructor plans from normalized constructor syntax.
The constructor's output supplies its exact result indices. Every field is
classified in its own dependent context, and exactly the recursive fields
produce calls, in source order. Calls refer to the actual field variables,
with extracted function arguments moved under all remaining fields.
This syntax generator is not yet a whole-declaration admission procedure.
-/

open Lean4Lean

namespace VibeMath.Research.DependentConstructorPlans

open RecursiveFieldParser RecursiveFieldSelection RecursiveArguments DependentMinors

/-- Move shared parameters beneath one more constructor field. -/
def underField (f : Family) : Family :=
  { f with parameters := f.parameters.map VExpr.lift }

/-- Classify every field in its preceding-field context, preserving independent entries. -/
def fields (names : List Lean.Name) : List Family → List VExpr → Option (List (Option Selected))
  | _, [] => some []
  | fs, A :: rest => do
    let r ← classify names fs A
    let rs ← fields names (fs.map underField) rest
    pure (r :: rs)

/-- Each position is certified in its correct dependent context. -/
inductive FieldsChecked (names : List Lean.Name) :
    List Family → List VExpr → List (Option Selected) → Prop where
  | nil {fs : List Family} : FieldsChecked names fs [] []
  | cons {fs : List Family} {A : VExpr} {rest : List VExpr}
      {r : Option Selected} {rs : List (Option Selected)} :
    Classified names fs A r → FieldsChecked names (fs.map underField) rest rs →
      FieldsChecked names fs (A :: rest) (r :: rs)

/-- Successful scanning classifies every actual constructor field. -/
theorem fields_sound {names : List Lean.Name} {fs : List Family} {domains : List VExpr}
    {rs : List (Option Selected)} (h : fields names fs domains = some rs) :
    FieldsChecked names fs domains rs := by
  induction domains generalizing fs rs with
  | nil => cases h; exact .nil
  | cons A rest ih =>
    obtain ⟨r, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, htail, heq⟩ := Option.bind_eq_some_iff.mp ht
    cases heq
    exact .cons (classify_sound hr) (ih htail)

/-- Every field satisfies the classifier's criterion in its preceding-field context. -/
def FieldsCovered (names : List Lean.Name) : List Family → List VExpr → Prop
  | _, [] => True
  | fs, A :: rest => Covered names fs A ∧ FieldsCovered names (fs.map underField) rest

/-- Scanning succeeds for every telescope whose individual fields are covered. -/
theorem fields_complete {names : List Lean.Name} {fs : List Family} {domains : List VExpr}
    (h : FieldsCovered names fs domains) : ∃ rs, fields names fs domains = some rs := by
  induction domains generalizing fs with
  | nil => exact ⟨[], rfl⟩
  | cons A rest ih =>
    obtain ⟨r, hr⟩ := classify_complete h.1
    obtain ⟨rs, hrs⟩ := ih h.2
    exact ⟨r :: rs, by simp [fields, hr, hrs]⟩

/-- Exact coverage of the normalized dependent field scanner. -/
theorem fields_iff (names : List Lean.Name) (fs : List Family) (domains : List VExpr) :
    (∃ rs, fields names fs domains = some rs) ↔ FieldsCovered names fs domains := by
  refine ⟨?_, fields_complete⟩
  rintro ⟨rs, h⟩
  induction domains generalizing fs rs with
  | nil => trivial
  | cons A rest ih =>
    obtain ⟨r, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, htail, _⟩ := Option.bind_eq_some_iff.mp ht
    exact ⟨(classify_iff names fs A).mp ⟨r, hr⟩, ih _ _ htail⟩

/-- Field classification preserves every position, including independent fields. -/
theorem FieldsChecked.length {names : List Lean.Name} {fs : List Family} {domains : List VExpr}
    {rs : List (Option Selected)} (h : FieldsChecked names fs domains rs) :
    rs.length = domains.length := by
  induction h <;> simp_all

/-- A recursive occurrence at a field position, counted from the newest field. -/
inductive Occurs : List (Option Selected) → Nat → Selected → Prop where
  | here {s : Selected} {rest : List (Option Selected)} :
    Occurs (some s :: rest) rest.length s
  | there {r : Option Selected} {rest : List (Option Selected)} {n : Nat} {s : Selected} :
    Occurs rest n s → Occurs (r :: rest) n s

/-- A generated call uses the actual field variable and its parsed recursive descriptor.
Motive and recursor interfaces are given before any constructor fields. -/
def makeCall (motive recursor : Lean.Name → VExpr) (total remaining : Nat) (s : Selected) : Call :=
  { argument := s.argument.lift (remaining + 1) 0
    family := s.family.expr.liftN (remaining + 1)
    motive := (motive s.family.name).liftN total
    recursor := (recursor s.family.name).liftN total
    field := .bvar remaining }

/-- Preserve source order and generate one call for each recursive field. -/
def calls (motive recursor : Lean.Name → VExpr) (total : Nat) : List (Option Selected) → List Call
  | [] => []
  | none :: rest => calls motive recursor total rest
  | some s :: rest => makeCall motive recursor total rest.length s :: calls motive recursor total rest

/-- Every generated call comes from a classified recursive field, and every such field produces a call. -/
theorem mem_calls (motive recursor : Lean.Name → VExpr) (total : Nat)
    (rs : List (Option Selected)) (c : Call) :
    c ∈ calls motive recursor total rs ↔
      ∃ n s, Occurs rs n s ∧ c = makeCall motive recursor total n s := by
  induction rs with
  | nil =>
    constructor
    · simp [calls]
    · rintro ⟨n, s, h, _⟩; cases h
  | cons r rest ih =>
    cases r with
    | none =>
      constructor
      · intro h
        obtain ⟨n, s, ho, hc⟩ := ih.mp h
        exact ⟨n, s, .there ho, hc⟩
      · rintro ⟨n, s, ho, hc⟩
        cases ho with
        | there ho => exact ih.mpr ⟨n, s, ho, hc⟩
    | some r =>
      constructor
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact ⟨rest.length, r, .here, h⟩
        · obtain ⟨n, s, ho, hc⟩ := ih.mp h
          exact ⟨n, s, .there ho, hc⟩
      · rintro ⟨n, s, ho, hc⟩
        cases ho with
        | here => exact List.mem_cons.mpr (Or.inl hc)
        | there ho => exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨n, s, ho, hc⟩))

/-- The number of generated calls is exactly the number of recursive classifications. -/
theorem calls_length (motive recursor : Lean.Name → VExpr) (total : Nat)
    (rs : List (Option Selected)) :
    (calls motive recursor total rs).length = (rs.filterMap id).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [calls, ih]

/-- Moving a selected field beneath the remaining constructor binders preserves its exact type. -/
theorem makeCall_field_type {fs : List Family} {e : VExpr} {s : Selected}
    (h : s.Correct fs e) (motive recursor : Lean.Name → VExpr) (total remaining : Nat) :
    (makeCall motive recursor total remaining s).argument.type
      (makeCall motive recursor total remaining s).family = e.liftN (remaining + 1) := by
  rw [makeCall, ← Argument.type_lift, h.2.1]

/-- A selected recursive field is an actual variable of the full constructor context,
with exactly the lifted type reconstructed by its descriptor. -/
theorem FieldsChecked.lookup {names : List Lean.Name} {fs : List Family} {domains : List VExpr}
    {rs : List (Option Selected)} (h : FieldsChecked names fs domains rs)
    (Γ : List VExpr) {n : Nat} {s : Selected} (ho : Occurs rs n s) :
    Lookup (DependentTelescope.context Γ domains) n
      ((s.argument.type s.family.expr).liftN (n + 1)) := by
  induction h generalizing Γ n s with
  | nil => cases ho
  | @cons fs A rest r rs hr ht ih =>
    cases ho with
    | here =>
      cases hr with
      | recursive hc _ _ =>
        rw [hc.2.1, ht.length]
        simpa only [DependentTelescope.context, VExpr.lift, VExpr.liftN_liftN,
          liftVar_base, Nat.add_zero, Nat.add_comm] using
          Lookup.weakN (DependentTelescope.context_lift (A :: Γ) rest)
            (Lookup.zero (Γ := Γ) (ty := A))
    | there ho => exact ih (A :: Γ) ho

/-- The generated call's field typing follows from the parsed constructor context;
it is not an extra assumption supplied for the generated computation rule. -/
theorem calls_field_typed {names : List Lean.Name} {fs : List Family} {domains : List VExpr}
    {rs : List (Option Selected)} (h : FieldsChecked names fs domains rs)
    (env : VEnv) (U : Nat) (Γ : List VExpr) (motive recursor : Lean.Name → VExpr)
    {c : Call} (hc : c ∈ calls motive recursor domains.length rs) :
    env.HasType U (DependentTelescope.context Γ domains) c.field (c.argument.type c.family) := by
  obtain ⟨n, s, ho, rfl⟩ := (mem_calls motive recursor domains.length rs c).mp hc
  change env.HasType U _ (.bvar n)
    ((s.argument.lift (n + 1) 0).type (s.family.expr.liftN (n + 1)))
  rw [← Argument.type_lift]
  exact VEnv.HasType.bvar (h.lookup Γ ho)

/-- Extract result indices and all recursive calls from the entire normalized constructor type. -/
def generate (names : List Lean.Name) (fs : List Family) (target : Family)
    (motive recursor : Lean.Name → VExpr) (type : VExpr) : Option Plan := do
  let v ← view type
  if matchesFamily target v then
    let rs ← fields names fs v.domains
    pure ⟨v.domains, (RecursiveFieldParser.argument target v).indices,
      calls motive recursor v.domains.length rs⟩
  else none

/-- Generated plans reconstruct the complete constructor type, keep its exact result arity,
and derive every recursive call from the classified source fields. -/
theorem generate_sound {names : List Lean.Name} {fs : List Family} {target : Family}
    {motive recursor : Lean.Name → VExpr} {type : VExpr} {p : Plan}
    (h : generate names fs target motive recursor type = some p) :
    p.constructorType target.expr = type ∧ p.resultIndices.length = target.numIndices ∧
      ∃ rs, FieldsChecked names fs p.domains rs ∧
        p.calls = calls motive recursor p.domains.length rs := by
  obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp h
  split at ht
  · rename_i hm
    obtain ⟨rs, hrs, heq⟩ := Option.bind_eq_some_iff.mp ht
    cases heq
    obtain ⟨hreconstruct, harity⟩ := matches_sound hm
    exact ⟨hreconstruct.trans (view_sound hv), harity, rs, fields_sound hrs, rfl⟩
  · cases ht

/-- Normalized constructor syntax has a matching output family and covered dependent fields. -/
def CoveredConstructor (names : List Lean.Name) (fs : List Family) (target : Family)
    (type : VExpr) : Prop :=
  ∃ v, view type = some v ∧ matchesFamily target v = true ∧ FieldsCovered names fs v.domains

/-- Every constructor meeting the explicit normalized syntax criterion has a generated plan. -/
theorem generate_complete {names : List Lean.Name} {fs : List Family} {target : Family}
    {type : VExpr} (h : CoveredConstructor names fs target type)
    (motive recursor : Lean.Name → VExpr) :
    ∃ p, generate names fs target motive recursor type = some p := by
  obtain ⟨v, hv, hm, hf⟩ := h
  obtain ⟨rs, hrs⟩ := fields_complete hf
  exact ⟨⟨v.domains, (RecursiveFieldParser.argument target v).indices,
    calls motive recursor v.domains.length rs⟩, by simp [generate, hv, hm, hrs]⟩

/-- Plan generation accepts exactly its stated normalized constructor grammar. -/
theorem generate_iff (names : List Lean.Name) (fs : List Family) (target : Family)
    (motive recursor : Lean.Name → VExpr) (type : VExpr) :
    (∃ p, generate names fs target motive recursor type = some p) ↔
      CoveredConstructor names fs target type := by
  refine ⟨?_, fun h => generate_complete h motive recursor⟩
  rintro ⟨p, h⟩
  obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp h
  split at ht
  · rename_i hm
    obtain ⟨rs, hrs, _⟩ := Option.bind_eq_some_iff.mp ht
    exact ⟨v, hv, hm, (fields_iff names fs v.domains).mp ⟨rs, hrs⟩⟩
  · cases ht

end VibeMath.Research.DependentConstructorPlans
