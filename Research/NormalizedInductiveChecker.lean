import Research.NormalizedInductiveCertificates

/-! A single-number certificate interface for normalized inductive admission.
This exposes the exact finite update needed by declaration-history checking.
-/

open Lean4Lean

namespace VibeMath.Research.NormalizedInductiveAdmission

open FiniteCertificates

/-- Decode all source and index proof data, then return the actual assembled finite environment. -/
def admit (objects : List VObject) (d : VInductDecl) (code : Nat) : Option (List VObject) := do
  let certificate ← Encodable.decode₂ InductiveAssembly.Certificate code
  let result ← InductiveAssembly.assemble objects d certificate
  return result.2

theorem admit_sound {objects objects' : List VObject} {d : VInductDecl} {code : Nat}
    (h : admit objects d code = some objects') : Step (environment objects) d (environment objects') := by
  obtain ⟨certificate, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨result, ha, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact sound ha

/-- Every semantic normalized step is realized by one numerical certificate. -/
theorem admit_complete {objects : List VObject} {d : VInductDecl} {env' : VEnv}
    (h : Step (environment objects) d env') :
    ∃ code objects', admit objects d code = some objects' ∧ environment objects' = env' := by
  obtain ⟨c, r, ha, he⟩ := complete h
  refine ⟨Encodable.encode c, r.2, ?_, he⟩
  simp [admit, Encodable.decode₂_encode, ha]

theorem admit_iff (objects : List VObject) (d : VInductDecl) (env' : VEnv) :
    (∃ code objects', admit objects d code = some objects' ∧ environment objects' = env') ↔
      Step (environment objects) d env' := by
  constructor
  · rintro ⟨code, objects', h, rfl⟩
    exact admit_sound h
  · exact admit_complete

theorem admit_ordered {objects objects' : List VObject} {d : VInductDecl} {code : Nat}
    (h : admit objects d code = some objects') (henv : (environment objects).Ordered) :
    (environment objects').Ordered := (admit_sound h).ordered henv

theorem admit_monotone {objects objects' : List VObject} {d : VInductDecl} {code : Nat}
    (h : admit objects d code = some objects') : environment objects ≤ environment objects' :=
  (admit_sound h).monotone

/-- Decoding the complete numerical certificate and computing the update are primitive recursive. -/
theorem admit_primrec : Primrec (fun p : List VObject × VInductDecl × Nat => admit p.1 p.2.1 p.2.2) := by
  unfold admit
  apply Primrec.option_bind (Primrec.decode₂.comp (Primrec.snd.comp Primrec.snd))
  have ha : Primrec (fun p : (List VObject × VInductDecl × Nat) × InductiveAssembly.Certificate =>
      (p.1.1, p.1.2.1, p.2)) := by primrec
  apply Primrec.option_bind (InductiveAssembly.assemble_primrec.comp ha)
  exact Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)

end VibeMath.Research.NormalizedInductiveAdmission
