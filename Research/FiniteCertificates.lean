import Research.CoreCertificates
import Research.FiniteSupport

/-!
# Proof checking from finite environment data

The checker takes only a finite list of declarations/equations and a finite
proof tree. Every proof in any core environment can be replayed using such
data, provided those exact observations belong to that environment. This does
not certify admission of the declarations: a valid safe declaration history
is still required for the eventual target, as is formal computability.
-/

open Lean4Lean

namespace VibeMath.Research.FiniteCertificates

open CoreSteps CoreCertificates

deriving instance DecidableEq for VObject

/-- Return the first matching constant header in the list, ignoring equation objects. -/
def lookupConstant : List VObject → Lean.Name → Option VConstant
  | [], _ => none
  | .const name ci :: rest, query =>
    if name = query then some ci else lookupConstant rest query
  | .defeq _ :: rest, query => lookupConstant rest query

/-- Interpret finite objects as an environment: constants use first-match lookup and equations use
list membership. -/
def environment (objects : List VObject) : VEnv where
  constants := lookupConstant objects
  defeqs df := VObject.defeq df ∈ objects

instance (objects : List VObject) : DecidablePred (environment objects).defeqs :=
  fun df => inferInstanceAs (Decidable (VObject.defeq df ∈ objects))

/-- Compatible observations can all be realized in one finite environment.
Repeated names are harmless because compatibility fixes their complete types. -/
theorem realize (env : VEnv) (objects : List VObject) (h : env.HasObjects objects) :
    (environment objects).HasObjects objects ∧ environment objects ≤ env := by
  induction objects with
  | nil =>
    refine ⟨trivial, ?_⟩
    constructor
    · intro name ci hc
      cases hc
    · intro df hd
      cases hd
  | cons object rest ih =>
    cases object with
    | const name ci =>
      obtain ⟨present, included⟩ := ih h.2
      have extension : environment rest ≤ environment (.const name ci :: rest) := by
        constructor
        · intro query value hc
          change (if name = query then some ci else lookupConstant rest query) = some value
          split <;> rename_i he
          · subst query
            exact h.1.symm.trans (included.constants hc)
          · exact hc
        · intro df hd
          exact List.mem_cons_of_mem _ hd
      constructor
      · exact ⟨by simp [environment, lookupConstant], present.mono extension⟩
      · constructor
        · intro query value hc
          change (if name = query then some ci else lookupConstant rest query) = some value at hc
          split at hc <;> rename_i he
          · subst query
            have : ci = value := Option.some.inj hc
            subst value
            exact h.1
          · exact included.constants hc
        · intro df hd
          apply included.defeqs
          simpa [environment] using hd
    | defeq equation =>
      obtain ⟨present, included⟩ := ih h.2
      have extension : environment rest ≤ environment (.defeq equation :: rest) := by
        constructor
        · intro query value hc
          exact hc
        · intro df hd
          exact List.mem_cons_of_mem _ hd
      constructor
      · exact ⟨by simp [environment], present.mono extension⟩
      · constructor
        · intro query value hc
          exact included.constants hc
        · intro df hd
          change VObject.defeq df ∈ VObject.defeq equation :: rest at hd
          rcases List.mem_cons.mp hd with he | hd
          · cases he
            exact h.1
          · exact included.defeqs hd

/-- Check a derivation tree in the environment represented by the finite object list. -/
def check (objects : List VObject) (tree : Tree) : Bool :=
  CoreCertificates.check (environment objects) tree

theorem check_iff (objects : List VObject) (j : Judgment) :
    (∃ tree, check objects tree = true ∧ tree.conclusion = j) ↔ j.Holds (environment objects) :=
  CoreCertificates.accepted_iff (environment objects) j

/-- Exact finite certificates for arbitrary core environments. Environment
membership remains explicit; no arbitrary axiom declarations are admitted. -/
theorem certificate_iff (env : VEnv) (j : Judgment) :
    (∃ objects : List VObject, ∃ tree : Tree,
      env.HasObjects objects ∧ check objects tree = true ∧ tree.conclusion = j) ↔ j.Holds env := by
  constructor
  · rintro ⟨objects, tree, present, accepted, conclusion⟩
    have h := (check_iff objects j).mp ⟨tree, accepted, conclusion⟩
    exact h.mono (realize env objects present).2
  · intro h
    obtain ⟨objects, present, replay⟩ := FiniteSupport.equality_supported h
    have hfinite := replay (environment objects) (realize env objects present).1
    obtain ⟨tree, accepted, conclusion⟩ := (check_iff objects j).mpr hfinite
    exact ⟨objects, tree, present, accepted, conclusion⟩

#print axioms realize
#print axioms certificate_iff

end VibeMath.Research.FiniteCertificates
