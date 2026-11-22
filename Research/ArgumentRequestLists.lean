import Research.ArgumentTypingComputability

/-! Certify finite batches of dependent index obligations with one numerical trace. -/

open Lean4Lean

namespace VibeMath.Research.ArgumentRequestLists

open CoreSteps DependentArguments

/-- Universe count, ambient context, dependent domains, and actual index expressions. -/
abbrev Request := Nat × List VExpr × List VExpr × List VExpr

/-- The ordinary dependent-argument judgment requested by the tuple. -/
def Holds (env : VEnv) (r : Request) : Prop := Typed env r.1 r.2.1 r.2.2.1 r.2.2.2

/-- Expand every dependent argument request into exact core typing judgments. -/
def generate : List Request → Option (List Judgment)
  | [] => some []
  | r :: rs => do
    let head ← ArgumentTypingRequests.generate r.1 r.2.1 r.2.2.1 r.2.2.2
    let tail ← generate rs
    return head ++ tail

theorem sound {env : VEnv} {rs : List Request} {js : List Judgment}
    (h : generate rs = some js) (ht : ∀ j ∈ js, j.Holds env) : ∀ r ∈ rs, Holds env r := by
  induction rs generalizing js with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨head, hh, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, htail, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ArgumentTypingRequests.sound hh (fun j hj => ht j (List.mem_append_left _ hj))
    · exact ih htail (fun j hj => ht j (List.mem_append_right _ hj)) s hs

theorem complete {env : VEnv} {rs : List Request} (h : ∀ r ∈ rs, Holds env r) :
    ∃ js, generate rs = some js ∧ ∀ j ∈ js, j.Holds env := by
  induction rs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨head, hh, ht⟩ := ArgumentTypingRequests.complete (h r (List.mem_cons_self ..))
    obtain ⟨tail, hg, hr⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    refine ⟨head ++ tail, by simp [generate, hh, hg], ?_⟩
    intro j hj
    exact (List.mem_append.mp hj).elim (ht j) (hr j)

/-- Check the generated batch with one finite core trace. -/
def check (objects : List VObject) (rs : List Request) (code : Nat) : Bool :=
  match generate rs with
  | none => false
  | some js => JudgmentCertificates.check objects js code

theorem check_sound {objects : List VObject} {rs : List Request} {code : Nat}
    (h : check objects rs code = true) : ∀ r ∈ rs, Holds (FiniteCertificates.environment objects) r := by
  unfold check at h
  cases hg : generate rs with
  | none => simp [hg] at h
  | some js => exact sound hg (JudgmentCertificates.sound (by simpa [hg] using h))

/-- A numerical batch certificate exists exactly when all the requested index judgments hold. -/
theorem check_iff (objects : List VObject) (rs : List Request) :
    (∃ code, check objects rs code = true) ↔ ∀ r ∈ rs, Holds (FiniteCertificates.environment objects) r := by
  constructor
  · rintro ⟨code, h⟩; exact check_sound h
  · intro h
    obtain ⟨js, hg, ht⟩ := complete h
    obtain ⟨code, hc⟩ := JudgmentCertificates.complete ht
    exact ⟨code, by simp [check, hg, hc]⟩

theorem generate_primrec : Primrec generate := by
  have hg : Primrec (fun r : Request =>
      ArgumentTypingRequests.generate r.1 r.2.1 r.2.2.1 r.2.2.2) :=
    ArgumentTypingRequests.generate_primrec.comp
      ((Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hj : Primrec (fun p : Unit × Request × Option (List Judgment) => do
      let head ← ArgumentTypingRequests.generate p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2
      let tail ← p.2.2
      pure (head ++ tail)) := by
    apply Primrec.option_bind (hg.comp (Primrec.fst.comp Primrec.snd))
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.run_primrec (fun (_ : Unit) (_ : Request) => ())
    (fun _ => some ([] : List Judgment))
    (fun _ r result => do
      let head ← ArgumentTypingRequests.generate r.1 r.2.1 r.2.2.1 r.2.2.2
      let tail ← result
      pure (head ++ tail)) (Primrec.const ()) (Primrec.const _) hj
  apply (h.comp Primrec.id (Primrec.const ())).of_eq
  intro rs
  dsimp only [id]
  induction rs <;> simp only [ListStateRecursion.run, generate, *]

theorem check_primrec : Primrec (fun p : List VObject × List Request × Nat => check p.1 p.2.1 p.2.2) := by
  have ha : Primrec (fun p : (List VObject × List Request × Nat) × List Judgment =>
      (p.1.1, p.2, p.1.2.2)) := by primrec
  have h := Primrec.option_casesOn (generate_primrec.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const false) (JudgmentCertificates.check_primrec.comp ha).to₂
  apply h.of_eq
  intro p
  unfold check
  cases generate p.2.1 <;> rfl

end VibeMath.Research.ArgumentRequestLists
