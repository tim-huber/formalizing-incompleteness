import Research.AdmissionRenaming
import Research.StructuredFreshNames
import Research.FiniteCertificates

/-!
Renaming a finite environment is exactly renaming its stored objects. Fixing
all names in those objects therefore fixes the environment itself, allowing
history renaming to retain a specified starting environment.
-/

open Lean4Lean

namespace VibeMath.Research.FiniteRenaming

open ConstantRenaming

variable (ρ : Equiv.Perm Lean.Name)

/-- Rename a finite constant object's name and type, or all expressions of an equation object. -/
def object : VObject → VObject
  | .const n ci => .const (ρ n) (constant ρ ci)
  | .defeq df => .defeq (equation ρ df)

/-- Collect the names defined or referenced by one finite object, including its header or equation
expressions. -/
def objectNames : VObject → List Lean.Name
  | .const n ci => n :: names ci.type
  | .defeq df => names df.lhs ++ names df.rhs ++ names df.type

/-- Concatenate the name supports of all finite objects, retaining duplicates. -/
def support (objects : List VObject) : List Lean.Name := objects.flatMap objectNames

theorem lookup (objects : List VObject) (n : Lean.Name) :
    FiniteCertificates.lookupConstant (objects.map (object ρ)) (ρ n) =
      (FiniteCertificates.lookupConstant objects n).map (constant ρ) := by
  induction objects with
  | nil => rfl
  | cons obj rest ih =>
    cases obj with
    | const m ci =>
      simp only [List.map_cons, object, FiniteCertificates.lookupConstant]
      by_cases he : m = n
      · simp [he]
      · have hn : ρ m ≠ ρ n := fun h => he (ρ.injective h)
        simp [he, hn, ih]
    | defeq df => exact ih

theorem environment (objects : List VObject) :
    ConstantRenaming.environment ρ (FiniteCertificates.environment objects) =
      FiniteCertificates.environment (objects.map (object ρ)) := by
  apply VEnv.ext
  · funext n
    obtain ⟨n, rfl⟩ := ρ.surjective n
    simpa only [ConstantRenaming.constants, FiniteCertificates.environment] using (lookup ρ objects n).symm
  · funext df
    apply propext
    change (∃ d, .defeq d ∈ objects ∧ equation ρ d = df) ↔
      .defeq df ∈ objects.map (object ρ)
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact List.mem_map.mpr ⟨.defeq d, hd, rfl⟩
    · intro h
      obtain ⟨o, ho, he⟩ := List.mem_map.mp h
      cases o with
      | const n ci => cases he
      | defeq d => exact ⟨d, ho, VObject.defeq.inj he⟩

theorem object_fixed (o : VObject) (h : ∀ n ∈ objectNames o, ρ n = n) : object ρ o = o := by
  cases o with
  | const n ci =>
    have hn := h n (List.mem_cons_self ..)
    have ht := expr_fixed ρ ci.type (fun n hn => h n (List.mem_cons_of_mem _ hn))
    cases ci
    simp [object, constant, hn, ht]
  | defeq df =>
    have hl := expr_fixed ρ df.lhs (fun n hn => h n (by simp [objectNames, hn]))
    have hr := expr_fixed ρ df.rhs (fun n hn => h n (by simp [objectNames, hn]))
    have ht := expr_fixed ρ df.type (fun n hn => h n (by simp [objectNames, hn]))
    cases df
    simp [object, equation, hl, hr, ht]

theorem environment_fixed (objects : List VObject)
    (h : ∀ n ∈ support objects, ρ n = n) :
    ConstantRenaming.environment ρ (FiniteCertificates.environment objects) =
      FiniteCertificates.environment objects := by
  rw [environment]
  congr 1
  calc
    objects.map (object ρ) = objects.map id := List.map_congr_left (fun o ho =>
      object_fixed ρ o (fun n hn => h n (List.mem_flatMap.mpr ⟨o, ho, hn⟩)))
    _ = objects := List.map_id objects

/-- A private renaming retains the exact starting environment, not merely an
isomorphic copy of it. The output history still uses the checked admission rules. -/
theorem history (objects : List VObject) (hf : AdmissionRenaming.FixesPolicy ρ)
    (hi : ∀ n ∈ support objects, ρ n = n) {ds : List VDecl} {env' : VEnv}
    (h : SafeAdmission.History (FiniteCertificates.environment objects) ds env')
    (hr : ∀ d ∈ ds, AdmissionRenaming.RespectsRecursors ρ d) :
    SafeAdmission.History (FiniteCertificates.environment objects)
      (ds.map (AdmissionRenaming.declaration ρ)) (ConstantRenaming.environment ρ env') := by
  have renamed := AdmissionRenaming.history ρ hf h hr
  rwa [environment_fixed ρ objects hi] at renamed

/-- Enough names remain even after protecting every name in the finite initial
interface, in addition to the privileged axiom and quotient names. Generated
string suffixes are preserved when both names are private. -/
theorem exists_permutation (objects : List VObject) (privateNames avoid : Finset Lean.Name)
    (hp : ∀ n ∈ privateNames, n ∉ AdmissionRenaming.protectedNames)
    (hi : ∀ n ∈ privateNames, n ∉ support objects) :
    ∃ σ : Equiv.Perm Lean.Name, AdmissionRenaming.FixesPolicy σ ∧
      (∀ n ∈ support objects, σ n = n) ∧
      (∀ n ∈ privateNames, σ n ∉ avoid) ∧
      (∀ n s, n ∈ privateNames → .str n s ∈ privateNames →
        σ (.str n s) = .str (σ n) s) := by
  obtain ⟨σ, hf, ha, hs⟩ := StructuredFreshNames.exists_permutation privateNames
    (AdmissionRenaming.protectedNames ++ support objects).toFinset avoid (by
      intro n hn
      simp only [List.mem_toFinset, List.mem_append, not_or]
      exact ⟨hp n hn, hi n hn⟩)
  exact ⟨σ, (fun n hn => hf n (by simp [hn])), (fun n hn => hf n (by simp [hn])), ha, hs⟩

end VibeMath.Research.FiniteRenaming
