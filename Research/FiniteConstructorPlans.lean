import Research.DependentPlanComputability
import Research.DependentConstructorTyping

/-! Constructor-plan generation from finite motive and recursor tables.
Every selected family's interface must be present. Missing interfaces reject
the request before plan generation, so no default lookup can supply a call.
The entire procedure has a primitive-recursion proof with no effectiveness premises.
-/

open Lean4Lean

namespace VibeMath.Research.FiniteConstructorPlans

open RecursiveFieldParser DependentConstructorPlans DependentCoding DependentComputability

/-- Named motive/recursor pairs, in first-match lookup order. -/
abbrev Table := List (Lean.Name × VExpr × VExpr)

/-- Exact name lookup in the finite interface table. -/
def lookup : Table → Lean.Name → Option (VExpr × VExpr)
  | [], _ => none
  | (key, data) :: rest, name => if name = key then some data else lookup rest name

/-- Total motive projection, used only after the finite availability check succeeds. -/
def motive (table : Table) (name : Lean.Name) : VExpr := ((lookup table name).getD default).1

/-- Total recursor projection, used only after the finite availability check succeeds. -/
def recursor (table : Table) (name : Lean.Name) : VExpr := ((lookup table name).getD default).2

/-- Check every required family name before constructing any plan. -/
def available (table : Table) : List Lean.Name → Bool
  | [] => true
  | name :: rest => (lookup table name).isSome && available table rest

theorem available_iff (table : Table) (names : List Lean.Name) :
    available table names = true ↔ ∀ name ∈ names, ∃ data, lookup table name = some data := by
  induction names with
  | nil => simp [available]
  | cons name rest ih => simp [available, ih, Option.isSome_iff_exists]

/-- All present entries supply their literal motive and recursor, without the fallback value. -/
theorem projections {table : Table} {name : Lean.Name} {data : VExpr × VExpr}
    (h : lookup table name = some data) :
    motive table name = data.1 ∧ recursor table name = data.2 := by
  simp [motive, recursor, h]

/-- Require the target and every selectable mutual family to have finite interface data. -/
def generate (table : Table) (names : List Lean.Name) (fs : List Family) (target : Family)
    (type : VExpr) : Option DependentMinors.Plan :=
  if available table (target.name :: fs.map Family.name) then
    DependentConstructorPlans.generate names fs target (motive table) (recursor table) type
  else none

/-- Finite generation preserves the source constructor and supplies all selected interface names. -/
theorem generate_sound {table : Table} {names : List Lean.Name} {fs : List Family} {target : Family}
    {type : VExpr} {p : DependentMinors.Plan} (h : generate table names fs target type = some p) :
    DependentConstructorPlans.generate names fs target (motive table) (recursor table) type = some p ∧
      ∀ name ∈ target.name :: fs.map Family.name, ∃ data, lookup table name = some data := by
  unfold generate at h
  split at h
  · exact ⟨h, (available_iff table _).mp ‹_›⟩
  · cases h

/-- Weakening shared parameters never changes the family name selected by a later field. -/
theorem selected_name {names : List Lean.Name} {fs : List Family} {domains : List VExpr}
    {rs : List (Option RecursiveFieldSelection.Selected)} (h : FieldsChecked names fs domains rs)
    {n : Nat} {s : RecursiveFieldSelection.Selected} (ho : Occurs rs n s) :
    s.family.name ∈ fs.map Family.name := by
  induction h generalizing n s with
  | nil => cases ho
  | cons hr ht ih =>
    cases ho with
    | here =>
      cases hr with
      | recursive hc _ _ => exact List.mem_map.mpr ⟨_, hc.1, rfl⟩
    | there ho => simpa only [List.map_map, Function.comp_def, underField] using ih ho

/-- Every generated call uses an actual table entry; default lookup values cannot occur. -/
theorem calls_present {table : Table} {names : List Lean.Name} {fs : List Family} {target : Family}
    {type : VExpr} {p : DependentMinors.Plan} (h : generate table names fs target type = some p)
    {c : DependentMinors.Call} (hc : c ∈ p.calls) :
    ∃ name data, lookup table name = some data ∧
      c.motive = data.1.liftN p.domains.length ∧ c.recursor = data.2.liftN p.domains.length := by
  obtain ⟨hg, ha⟩ := generate_sound h
  obtain ⟨_, _, rs, hs, heq⟩ := DependentConstructorPlans.generate_sound hg
  obtain ⟨n, s, ho, rfl⟩ :=
    (mem_calls (motive table) (recursor table) p.domains.length rs c).mp (heq ▸ hc)
  obtain ⟨data, hd⟩ := ha s.family.name (List.mem_cons_of_mem _ (selected_name hs ho))
  exact ⟨s.family.name, data, hd, by simp [makeCall, motive, hd], by simp [makeCall, recursor, hd]⟩

/-- Exact acceptance criterion for the fully finite constructor-plan generator. -/
theorem generate_iff (table : Table) (names : List Lean.Name) (fs : List Family) (target : Family)
    (type : VExpr) :
    (∃ p, generate table names fs target type = some p) ↔
      available table (target.name :: fs.map Family.name) = true ∧
        CoveredConstructor names fs target type := by
  unfold generate
  split
  · simp only [true_and, DependentConstructorPlans.generate_iff, *]
  · simp_all

theorem lookup_primrec : Primrec₂ lookup := by
  have hj : Primrec (fun p : Lean.Name × (Lean.Name × VExpr × VExpr) × Option (VExpr × VExpr) =>
      if p.1 = p.2.1.1 then some p.2.1.2 else p.2.2) :=
    Primrec.ite (Primrec.eq.comp (by primrec) (by primrec)) (by primrec) (by primrec)
  have h := ListStateRecursion.run_primrec
    (fun (name : Lean.Name) (_ : Lean.Name × VExpr × VExpr) => name)
    (fun _ => (none : Option (VExpr × VExpr)))
    (fun name entry rest => if name = entry.1 then some entry.2 else rest)
    (by primrec) (Primrec.const none) hj
  apply h.of_eq
  intro table name
  induction table with
  | nil => rfl
  | cons entry table ih => cases entry; simp only [ListStateRecursion.run, lookup, ih]

theorem motive_primrec : Primrec₂ motive :=
  Primrec.fst.comp (Primrec.option_getD_default.comp lookup_primrec)

theorem recursor_primrec : Primrec₂ recursor :=
  Primrec.snd.comp (Primrec.option_getD_default.comp lookup_primrec)

theorem available_primrec : Primrec₂ available := by
  have hj : Primrec (fun p : Table × Lean.Name × Bool => (lookup p.1 p.2.1).isSome && p.2.2) :=
    Primrec.and.comp (Primrec.option_isSome.comp (lookup_primrec.comp (by primrec) (by primrec)))
      (by primrec)
  have h := ListStateRecursion.run_primrec
    (fun (table : Table) (_ : Lean.Name) => table) (fun _ => true)
    (fun table name rest => (lookup table name).isSome && rest) (by primrec) (Primrec.const true) hj
  apply (h.comp Primrec.snd Primrec.fst).to₂.of_eq
  intro table names
  induction names <;> simp only [ListStateRecursion.run, available, *]

/-- The whole finite procedure, including all lookups and availability checks, is primitive recursive. -/
theorem generate_primrec : Primrec (fun p : Table × List Lean.Name × List Family × Family × VExpr =>
    generate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold generate
  apply Primrec.ite
    (Primrec.eq.comp (available_primrec.comp Primrec.fst
      (Primrec.list_cons.comp (family_name (by primrec))
        (Primrec.list_map (by primrec) (family_name Primrec.snd).to₂))) (Primrec.const true))
    (DependentComputability.generate_primrec motive recursor motive_primrec recursor_primrec)
    (Primrec.const none)

end VibeMath.Research.FiniteConstructorPlans
