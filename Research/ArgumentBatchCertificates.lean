import Research.ArgumentRequestLists

/-! One numerical core trace certifies every member of any finite collection of
dependent argument batches. Empty batches and partial request extraction are
handled without assuming that a supplied trace decodes successfully.
-/

open Lean4Lean

namespace VibeMath.Research.ArgumentRequestLists

open CoreSteps CoreCertificates TraceCertificates FiniteCertificates

theorem batch_trace {env : VEnv} {batches : List (List Request)}
    (h : ∀ rs ∈ batches, ∀ r ∈ rs, Holds env r) :
    ∃ ss : List Step, Valid env ss ∧ ∀ rs ∈ batches,
      ∃ js, generate rs = some js ∧ ∀ j ∈ js, j ∈ ss.map Step.conclusion := by
  induction batches with
  | nil => exact ⟨[], trivial, by simp⟩
  | cons rs batches ih =>
    obtain ⟨js, hg, ht⟩ := complete (h rs (List.mem_cons_self ..))
    obtain ⟨ss, hv, hm⟩ := JudgmentCertificates.finite_trace ht
    obtain ⟨tail, hv', hb⟩ := ih (fun qs hq => h qs (List.mem_cons_of_mem _ hq))
    refine ⟨ss ++ tail, append_valid hv hv', ?_⟩
    intro qs hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨js, hg, ?_⟩
      intro j hj
      rw [List.map_append]
      exact List.mem_append_left _ (hm j hj)
    · obtain ⟨ks, hk, hm'⟩ := hb qs hq
      refine ⟨ks, hk, ?_⟩
      intro j hj
      rw [List.map_append]
      exact List.mem_append_right _ (hm' j hj)

/-- All true dependent argument batches share one finite numerical certificate. -/
theorem batch_complete {objects : List VObject} {batches : List (List Request)}
    (h : ∀ rs ∈ batches, ∀ r ∈ rs, Holds (environment objects) r) :
    ∃ code, ∀ rs ∈ batches, check objects rs code = true := by
  obtain ⟨ss, hv, hb⟩ := batch_trace h
  refine ⟨Encodable.encode ss, ?_⟩
  intro rs hr
  obtain ⟨js, hg, hm⟩ := hb rs hr
  unfold check
  rw [hg]
  apply List.all_eq_true.mpr
  intro j hj
  exact (checkCode_iff ..).mpr ⟨ss, Encodable.decode₂_encode ss, hv, hm j hj⟩

/-- Successful finite request extraction and ordinary typing suffice for a common code. -/
theorem partial_batch_complete {α : Type*} {objects : List VObject} {items : List α}
    {requests : α → Option (List Request)}
    (h : ∀ a ∈ items, ∃ rs, requests a = some rs ∧ ∀ r ∈ rs, Holds (environment objects) r) :
    ∃ code, ∀ a ∈ items, ((requests a).map (fun rs => check objects rs code)).getD false = true := by
  have hb : ∀ rs ∈ items.map (fun a => (requests a).getD []), ∀ r ∈ rs, Holds (environment objects) r := by
    intro rs hrs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrs
    obtain ⟨qs, hq, ht⟩ := h a ha
    simpa only [hq, Option.getD_some] using ht
  obtain ⟨code, hc⟩ := batch_complete hb
  refine ⟨code, ?_⟩
  intro a ha
  obtain ⟨rs, hr, _⟩ := h a ha
  have hm : rs ∈ items.map (fun a => (requests a).getD []) :=
    List.mem_map.mpr ⟨a, ha, by simp [hr]⟩
  simpa only [hr, Option.map_some, Option.getD_some] using hc rs hm

end VibeMath.Research.ArgumentRequestLists
