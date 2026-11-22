import Research.TraceComputability

/-! One finite numerical trace can certify a complete finite list of judgments.
This supports generated declaration obligations without a separate trusted
checker or an externally assumed typing predicate.
-/

open Lean4Lean

namespace VibeMath.Research.JudgmentCertificates

open CoreSteps CoreCertificates TraceCertificates FiniteCertificates

/-- Require every requested judgment to occur in the same checked numerical trace. -/
def check (objects : List VObject) (requests : List Judgment) (code : Nat) : Bool :=
  requests.all fun j => checkCode objects j code

theorem sound {objects : List VObject} {requests : List Judgment} {code : Nat}
    (h : check objects requests code = true) :
    ∀ j ∈ requests, j.Holds (environment objects) := by
  have h := List.all_eq_true.mp h
  intro j hj
  exact (numerical_certificate_iff objects j).mp ⟨code, h j hj⟩

theorem finite_trace {env : VEnv} {requests : List Judgment}
    (h : ∀ j ∈ requests, j.Holds env) :
    ∃ ss : List Step, Valid env ss ∧ ∀ j ∈ requests, j ∈ ss.map Step.conclusion := by
  induction requests with
  | nil => exact ⟨[], trivial, by simp⟩
  | cons j rest ih =>
    obtain ⟨ss, hs, hj⟩ := (TraceCertificates.certificate_iff env j).mpr (h j (List.mem_cons_self ..))
    obtain ⟨tail, ht, hm⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨ss ++ tail, append_valid hs ht, ?_⟩
    intro k hk
    rw [List.map_append]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact List.mem_append_left _ hj
    · exact List.mem_append_right _ (hm k hk)

theorem complete {objects : List VObject} {requests : List Judgment}
    (h : ∀ j ∈ requests, j.Holds (environment objects)) :
    ∃ code, check objects requests code = true := by
  obtain ⟨ss, hs, hm⟩ := finite_trace h
  refine ⟨Encodable.encode ss, List.all_eq_true.mpr ?_⟩
  intro j hj
  exact (checkCode_iff objects j _).mpr ⟨ss, Encodable.decode₂_encode ss, hs, hm j hj⟩

/-- The finite certificate format loses none of the requested core judgments. -/
theorem certificate_iff (objects : List VObject) (requests : List Judgment) :
    (∃ code, check objects requests code = true) ↔ ∀ j ∈ requests, j.Holds (environment objects) :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

theorem check_primrec : Primrec (fun p : List VObject × List Judgment × Nat => check p.1 p.2.1 p.2.2) := by
  have hc : PrimrecRel (fun (j : Judgment) (s : List VObject × Nat) => checkCode s.1 j s.2 = true) :=
    Primrec.eq.comp
      (checkCode_primrec.comp
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
      (Primrec.const true)
  have hall := hc.forall_mem_list.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  apply Primrec.of_eq hall.decide
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [check]

end VibeMath.Research.JudgmentCertificates
