import Research.AdmissionHistory

/-!
Recursive enumerability across all finite histories of the completed safe
rules. This is existential derivability in extensions, not yet the full Lean
proof system: general inductive admission remains separate. The downstream
HistoryAmalgamation module combines branches over a prepared finite interface.
-/

open Lean4Lean

namespace VibeMath.Research.ExtensionEnumeration

open CoreSteps FiniteCertificates AdmissionHistory

/-- A core judgment proved after a finite safe history from the supplied environment. -/
def Derivable (initial : VEnv) (j : Judgment) : Prop :=
  ∃ ds env', SafeAdmission.History initial ds env' ∧ j.Holds env'

/-- A list of certified declaration entries followed by the numerical code of a proof trace in the
resulting environment. -/
abbrev Certificate := List Entry × Nat

/-- Replay the certified history, then check the final trace against judgment `j` in the resulting
finite environment. -/
def check (initial : List VObject) (j : Judgment) (c : Certificate) : Bool :=
  match run initial c.1 with
  | none => false
  | some objects => TraceCertificates.checkCode objects j c.2

theorem correct (initial : List VObject) (j : Judgment) :
    (∃ c, check initial j c = true) ↔ Derivable (environment initial) j := by
  constructor
  · rintro ⟨⟨entries, code⟩, h⟩
    unfold check at h
    cases hr : run initial entries with
    | none => simp [hr] at h
    | some objects =>
      rw [hr] at h
      exact ⟨entries.map Prod.fst, environment objects, sound hr,
        (TraceCertificates.numerical_certificate_iff objects j).mp ⟨code, h⟩⟩
  · rintro ⟨ds, env', hh, hj⟩
    obtain ⟨entries, objects, _, hr, he⟩ := complete hh
    rw [← he] at hj
    obtain ⟨code, hc⟩ := (TraceCertificates.numerical_certificate_iff objects j).mpr hj
    exact ⟨(entries, code), by simp only [check, hr]; exact hc⟩

theorem check_primrec : Primrec (fun p : (List VObject × Judgment) × Certificate =>
    check p.1.1 p.1.2 p.2) := by
  have hr : Primrec (fun p : (List VObject × Judgment) × Certificate => run p.1.1 p.2.1) :=
    run_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : (List VObject × Judgment) × Certificate) (os : List VObject) =>
      TraceCertificates.checkCode os p.1.2 p.2.2) :=
    TraceCertificates.checkCode_primrec.comp
      (Primrec.snd.pair ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have h := Primrec.option_casesOn hr (Primrec.const false) hs
  apply h.of_eq
  intro p
  unfold check
  cases run p.1.1 p.2.1 <;> rfl

theorem derivability_re (initial : List VObject) : REPred (Derivable (environment initial)) := by
  have hc : Primrec (fun p : Judgment × Certificate => check initial p.1 p.2) :=
    check_primrec.comp (((Primrec.const initial).pair Primrec.fst).pair Primrec.snd)
  have hp : PrimrecPred (fun p : Judgment × Certificate => check initial p.1 p.2 = true) :=
    Primrec.eq.comp hc (Primrec.const true)
  exact hp.computablePred.to_re.projection.of_eq (correct initial)

end VibeMath.Research.ExtensionEnumeration
