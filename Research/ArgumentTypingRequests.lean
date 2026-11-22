import Research.DependentArguments
import Research.JudgmentCertificates

/-! Generate the exact ordinary typing obligations for a dependent argument list.
Each supplied argument is substituted into all later domains before their
judgments are generated. This is the finite source of index certificates.
-/

open Lean4Lean

namespace VibeMath.Research.ArgumentTypingRequests

open DependentArguments CoreSteps

/-- Request the exact dependent argument judgments, rejecting arity mismatch. -/
def generate (U : Nat) (Γ : List VExpr) : List VExpr → List VExpr → Option (List Judgment)
  | [], [] => some []
  | A :: ds, a :: args =>
    (generate U Γ (DependentTelescope.instantiate a 0 ds) args).map
      (fun js => (⟨U, Γ, a, a, A⟩ : Judgment) :: js)
  | _, _ => none

theorem sound {env : VEnv} {U : Nat} {Γ ds args : List VExpr} {js : List Judgment}
    (h : generate U Γ ds args = some js) (ht : ∀ j ∈ js, j.Holds env) :
    Typed env U Γ ds args := by
  induction args generalizing ds js with
  | nil => cases ds <;> cases h; exact .nil
  | cons a args ih =>
    cases ds with
    | nil => cases h
    | cons A ds =>
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .cons (ht _ (List.mem_cons_self ..))
        (ih hr (fun j hj => ht j (List.mem_cons_of_mem _ hj)))

theorem complete {env : VEnv} {U : Nat} {Γ ds args : List VExpr}
    (h : Typed env U Γ ds args) :
    ∃ js, generate U Γ ds args = some js ∧ ∀ j ∈ js, j.Holds env := by
  induction h with
  | nil => exact ⟨[], rfl, by simp⟩
  | @cons A a ds args ha _ ih =>
    obtain ⟨js, hj, ht⟩ := ih
    refine ⟨⟨U, Γ, a, a, A⟩ :: js, by simp [generate, hj], ?_⟩
    intro j hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ha
    · exact ht j hmem

/-- Generated requests characterize the original dependent-argument typing relation exactly. -/
theorem generate_iff (env : VEnv) (U : Nat) (Γ ds args : List VExpr) :
    (∃ js, generate U Γ ds args = some js ∧ ∀ j ∈ js, j.Holds env) ↔ Typed env U Γ ds args :=
  ⟨fun ⟨_, hg, ht⟩ => sound hg ht, complete⟩

/-- Verify all generated argument obligations using one finite core trace. -/
def check (objects : List VObject) (U : Nat) (Γ ds args : List VExpr) (code : Nat) : Bool :=
  match generate U Γ ds args with
  | none => false
  | some js => JudgmentCertificates.check objects js code

theorem check_sound {objects : List VObject} {U : Nat} {Γ ds args : List VExpr} {code : Nat}
    (h : check objects U Γ ds args code = true) :
    Typed (FiniteCertificates.environment objects) U Γ ds args := by
  unfold check at h
  cases hg : generate U Γ ds args with
  | none => simp [hg] at h
  | some js => exact sound hg (JudgmentCertificates.sound (by simpa [hg] using h))

/-- Numerical index certificates exist exactly for true dependent argument judgments. -/
theorem check_iff (objects : List VObject) (U : Nat) (Γ ds args : List VExpr) :
    (∃ code, check objects U Γ ds args code = true) ↔
      Typed (FiniteCertificates.environment objects) U Γ ds args := by
  constructor
  · rintro ⟨code, h⟩; exact check_sound h
  · intro h
    obtain ⟨js, hj, ht⟩ := complete h
    obtain ⟨code, hc⟩ := JudgmentCertificates.complete ht
    exact ⟨code, by simp [check, hj, hc]⟩

end VibeMath.Research.ArgumentTypingRequests
