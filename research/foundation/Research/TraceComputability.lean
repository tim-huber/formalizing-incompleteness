import Research.TraceCertificates
import Research.Transfer

/-! A primitive-recursive certificate predicate for all finite-environment core proofs. -/

open Lean4Lean

namespace VibeMath.Research.TraceCertificates

open CoreSteps CoreCertificates

theorem conclusions_primrec : Primrec (fun ss : List Step => ss.map Step.conclusion) :=
  Primrec.list_map Primrec.id (conclusion_primrec.comp₂ Primrec₂.right)

theorem conclusion_mem_primrec : PrimrecRel (fun (j : Judgment) (ss : List Step) =>
    j ∈ ss.map Step.conclusion) := by
  have hm : PrimrecRel (fun (j : Judgment) (js : List Judgment) => j ∈ js) :=
    (Primrec.eq (α := Judgment)).exists_mem_list.swap.of_eq fun j js => by simp
  exact hm.comp Primrec.fst (conclusions_primrec.comp Primrec.snd)

/-- Every required premise occurs among the conclusions of the supplied suffix; order and repeated
uses do not require distinct positions. -/
def PremisesPresent (s : Step) (ss : List Step) : Prop :=
  ∀ j ∈ s.premises, j ∈ ss.map Step.conclusion

theorem premisesPresent_primrec : PrimrecRel PremisesPresent :=
  conclusion_mem_primrec.forall_mem_list.comp (premises_primrec.comp Primrec.fst) Primrec.snd

instance (s : Step) (ss : List Step) : Decidable (PremisesPresent s ss) :=
  inferInstanceAs (Decidable (∀ j ∈ s.premises, j ∈ ss.map Step.conclusion))

/-- Check side conditions and suffix-premise membership for every step in a finite-environment
trace. -/
def check (objects : List VObject) : List Step → Bool
  | [] => true
  | s :: ss => decide (s.Conditions (FiniteCertificates.environment objects)) &&
      decide (PremisesPresent s ss) && check objects ss

theorem check_iff (objects : List VObject) (ss : List Step) :
    check objects ss = true ↔ Valid (FiniteCertificates.environment objects) ss := by
  induction ss <;> simp [check, Valid, PremisesPresent, *, and_assoc]

theorem check_primrec : Primrec₂ check := by
  have hstep : Primrec₂ (fun (p : List VObject × List Step) (r : Step × List Step × Bool) =>
      decide (r.1.Conditions (FiniteCertificates.environment p.1)) &&
        decide (PremisesPresent r.1 r.2.1) && r.2.2) :=
    Primrec.and.comp
      (Primrec.and.comp
        (conditions_primrec.decide.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (premisesPresent_primrec.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h := Primrec.list_rec Primrec.snd (Primrec.const true) hstep
  apply h.of_eq
  rintro ⟨objects, ss⟩
  dsimp only
  induction ss <;> simp [check, *]

theorem valid_primrec : PrimrecRel (fun (objects : List VObject) ss =>
    Valid (FiniteCertificates.environment objects) ss) :=
  (Primrec.eq.comp check_primrec (Primrec.const true)).of_eq fun p => check_iff p.1 p.2

/-- Decode a trace code, verify all steps, and require the requested judgment to appear among its
conclusions. -/
def checkCode (objects : List VObject) (j : Judgment) (code : Nat) : Bool :=
  match Encodable.decode₂ (List Step) code with
  | none => false
  | some ss => check objects ss && decide (j ∈ ss.map Step.conclusion)

theorem checkCode_primrec : Primrec (fun p : List VObject × Judgment × Nat =>
    checkCode p.1 p.2.1 p.2.2) := by
  have hs : Primrec₂ (fun (p : List VObject × Judgment × Nat) (ss : List Step) =>
      check p.1 ss && decide (p.2.1 ∈ ss.map Step.conclusion)) :=
    Primrec.and.comp
      (check_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (conclusion_mem_primrec.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have h := Primrec.option_casesOn
    (Primrec.decode₂.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const false) hs
  apply h.of_eq
  intro p
  unfold checkCode
  cases Encodable.decode₂ (List Step) p.2.2 <;> rfl

theorem checkCode_iff (objects : List VObject) (j : Judgment) (n : Nat) :
    checkCode objects j n = true ↔ ∃ ss : List Step,
      Encodable.decode₂ (List Step) n = some ss ∧
      Valid (FiniteCertificates.environment objects) ss ∧ j ∈ ss.map Step.conclusion := by
  unfold checkCode
  cases hd : Encodable.decode₂ (List Step) n <;> simp [check_iff]

theorem numerical_certificate_iff (objects : List VObject) (j : Judgment) :
    (∃ n : Nat, checkCode objects j n = true) ↔ j.Holds (FiniteCertificates.environment objects) := by
  rw [← certificate_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨ss, _, hs, hj⟩ := (checkCode_iff objects j n).mp hn
    exact ⟨ss, hs, hj⟩
  · rintro ⟨ss, hs, hj⟩
    exact ⟨Encodable.encode ss, (checkCode_iff objects j _).mpr
      ⟨ss, Encodable.decode₂_encode ss, hs, hj⟩⟩

theorem provability_re (objects : List VObject) :
    REPred (fun j : Judgment => j.Holds (FiniteCertificates.environment objects)) := by
  have hc : Primrec (fun p : Judgment × Nat => checkCode objects p.1 p.2) :=
    checkCode_primrec.comp ((Primrec.const objects).pair Primrec.id)
  have hp : PrimrecPred (fun p : Judgment × Nat => checkCode objects p.1 p.2 = true) :=
    Primrec.eq.comp hc (Primrec.const true)
  exact hp.computablePred.to_re.projection.of_eq (numerical_certificate_iff objects)

end VibeMath.Research.TraceCertificates
