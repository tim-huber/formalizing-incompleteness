import Research.AdmissionComputability

/-!
Finite certified declaration histories. Successful execution is exactly a
history of the completed safe rules; the previous environment is threaded
through every check. A certificate cannot make a declaration available early.
-/

open Lean4Lean

namespace VibeMath.Research.AdmissionHistory

open FiniteCertificates FiniteAdmission AdmissionCertificates

/-- A declaration paired with its ordinary typing traces or complete inductive certificate. -/
abbrev Entry := VDecl × Certificate

/-- Check one declaration certificate, then apply its finite-environment update; return `none` on
failure. -/
def advance (objects : List VObject) (entry : Entry) : Option (List VObject) :=
  if check objects entry.1 entry.2 then certifiedUpdate objects entry.1 entry.2.2.1 else none

/-- Replay entries in order, stopping at the first rejected certificate or failed environment
update. -/
def run (objects : List VObject) : List Entry → Option (List VObject)
  | [] => some objects
  | entry :: rest => (advance objects entry).bind (fun next => run next rest)

theorem advance_sound {objects objects' : List VObject} {entry : Entry}
    (h : advance objects entry = some objects') :
    SafeAdmission.Step (environment objects) entry.1 (environment objects') := by
  unfold advance at h
  split at h
  · exact step_sound (by assumption) h
  · cases h

theorem sound {objects objects' : List VObject} {entries : List Entry}
    (h : run objects entries = some objects') :
    SafeAdmission.History (environment objects) (entries.map Prod.fst) (environment objects') := by
  induction entries generalizing objects with
  | nil => cases h; exact .nil
  | cons entry rest ih =>
    obtain ⟨next, hadvance, hrun⟩ := Option.bind_eq_some_iff.mp h
    exact .cons (advance_sound hadvance) (ih hrun)

theorem complete {objects : List VObject} {ds : List VDecl} {env' : VEnv}
    (h : SafeAdmission.History (environment objects) ds env') :
    ∃ entries objects', entries.map Prod.fst = ds ∧ run objects entries = some objects' ∧
      environment objects' = env' := by
  induction ds generalizing objects env' with
  | nil => cases h; exact ⟨[], objects, rfl, rfl, rfl⟩
  | cons d ds ih =>
    cases h with
    | cons hstep hrest =>
      obtain ⟨cert, next, hc, hu, he⟩ := step_complete hstep
      rw [← he] at hrest
      obtain ⟨entries, final, hds, hrun, henv⟩ := ih hrest
      refine ⟨(d, cert) :: entries, final, by simp [hds], ?_, henv⟩
      simp [run, advance, hc, hu, hrun]

theorem ordered {objects objects' : List VObject} {entries : List Entry}
    (ordered : (environment objects).Ordered) (h : run objects entries = some objects') :
    (environment objects').Ordered := (sound h).ordered ordered

theorem allowed {objects objects' : List VObject} {entries : List Entry}
    (h : run objects entries = some objects') :
    ∀ d ∈ entries.map Prod.fst, DeclarationPolicy.Allowed d := (sound h).allowed

private theorem foldl_none (entries : List Entry) :
    entries.foldl (fun state entry => state.bind (fun os => advance os entry)) none = none := by
  induction entries <;> simp [*]

theorem run_eq_foldl (objects : List VObject) (entries : List Entry) :
    run objects entries =
      entries.foldl (fun state entry => state.bind (fun os => advance os entry)) (some objects) := by
  induction entries generalizing objects with
  | nil => rfl
  | cons entry rest ih =>
    simp only [run, List.foldl_cons]
    cases h : advance objects entry with
    | none => simp [h, foldl_none]
    | some next => simpa [h] using ih next

theorem advance_primrec : Primrec₂ advance := by
  unfold advance
  apply Primrec.ite
  · exact (Primrec.eq.comp (AdmissionComputability.check_primrec.comp
      ((Primrec.fst.pair (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.const true))
  · exact AdmissionComputability.certifiedUpdate_primrec.comp
      ((Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
        (Primrec.fst.comp Primrec.snd))
  · exact Primrec.const none

theorem run_primrec : Primrec₂ run := by
  have hstep : Primrec₂ (fun (_ : List VObject × List Entry)
      (s : Option (List VObject) × Entry) => s.1.bind (fun os => advance os s.2)) := by
    apply Primrec.option_bind (Primrec.fst.comp Primrec.snd)
    exact advance_primrec.comp₂ Primrec₂.right
      (Primrec.snd.comp₂ (Primrec.snd.comp₂ Primrec₂.left))
  have h := Primrec.list_foldl Primrec.snd (Primrec.option_some.comp Primrec.fst) hstep
  exact h.of_eq (fun p => (run_eq_foldl p.1 p.2).symm)

end VibeMath.Research.AdmissionHistory
