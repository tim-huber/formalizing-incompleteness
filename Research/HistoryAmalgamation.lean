import Research.DeclarationReplay
import Research.FiniteRenaming
import Research.AdmissionHistory

/-!
Combine two completed safe histories from a finite starting interface. The
interface must already contain the privileged names and every name appearing
in its stored objects. One branch is renamed privately and replayed after the
other. This theorem does not supply the unfinished general inductive rules.
-/

open Lean4Lean

namespace VibeMath.Research.HistoryAmalgamation

open DeclarationReplay

/-- Finite interface facts, to be established for the eventual standard environment. -/
structure Ready (objects : List VObject) : Prop where
  protected_present : ∀ n ∈ AdmissionRenaming.protectedNames,
    (FiniteCertificates.environment objects).contains n
  support_present : ∀ n ∈ FiniteRenaming.support objects,
    (FiniteCertificates.environment objects).contains n

private theorem regular_step {env env' : VEnv} {d : VDecl}
    (hp : ∀ n ∈ AdmissionRenaming.protectedNames, env.contains n)
    (h : SafeAdmission.Step env d env') : Regular d := by
  cases h with
  | definition | admitOpaque | checkExample | wrapper | unary | polynomial | normalized | converted => trivial
  | admitAxiom ha _ hc =>
    rcases DeclarationPolicy.allowedAxiom_name ha with hn | hn | hn
    · obtain ⟨ci, hi⟩ := hp ``propext (by decide)
      simp [VEnv.addConst, hn, hi] at hc
    · obtain ⟨ci, hi⟩ := hp ``Classical.choice (by decide)
      simp [VEnv.addConst, hn, hi] at hc
    · obtain ⟨ci, hi⟩ := hp ``Quot.sound (by decide)
      simp [VEnv.addConst, hn, hi] at hc
  | quotient _ hc =>
    obtain ⟨ci, hi⟩ := hp ``Quot (by decide)
    simp [VEnv.addQuot, VEnv.addConst, hi] at hc

theorem regular_history {env env' : VEnv} {ds : List VDecl}
    (hp : ∀ n ∈ AdmissionRenaming.protectedNames, env.contains n)
    (h : SafeAdmission.History env ds env') : ∀ d ∈ ds, Regular d := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact regular_step hp hs
    · apply ih _ d hd
      intro n hn
      obtain ⟨ci, hc⟩ := hp n hn
      exact ⟨ci, hs.monotone.constants hc⟩

private theorem introduced_rename (ρ : Equiv.Perm Lean.Name) (d : VDecl)
    (hr : AdmissionRenaming.RespectsRecursors ρ d) :
    introduced (AdmissionRenaming.declaration ρ d) = (introduced d).map ρ := by
  cases d with
  | induct block =>
    simp only [AdmissionRenaming.declaration, introduced, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro t ht
    simp [AdmissionRenaming.inductiveType, AdmissionRenaming.constVal,
      List.map_map, Function.comp_def, hr t ht]
  | _ => rfl

theorem newNames_rename (ρ : Equiv.Perm Lean.Name) (ds : List VDecl)
    (hr : ∀ d ∈ ds, AdmissionRenaming.RespectsRecursors ρ d) :
    newNames (ds.map (AdmissionRenaming.declaration ρ)) = (newNames ds).map ρ := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [newNames, List.map_cons, List.flatMap_cons, List.map_append]
    rw [introduced_rename ρ d (hr _ (List.mem_cons_self ..))]
    exact congrArg ((introduced d).map ρ ++ ·)
      (ih (fun d hd => hr d (List.mem_cons_of_mem _ hd)))

theorem lookup_support {objects : List VObject} {n : Lean.Name} {ci : VConstant}
    (h : FiniteCertificates.lookupConstant objects n = some ci) :
    n ∈ FiniteRenaming.support objects := by
  induction objects with
  | nil => cases h
  | cons o os ih =>
    cases o with
    | const q cj =>
      change (if q = n then some cj else FiniteCertificates.lookupConstant os n) = some ci at h
      by_cases he : q = n
      · subst q
        simp [FiniteRenaming.support, FiniteRenaming.objectNames]
      · simp only [he, ite_false] at h
        exact List.mem_append_right _ (ih h)
    | defeq df => exact List.mem_append_right _ (ih h)

/-- One branch remains unchanged; the other is mapped by a permutation fixing
both the policy and the complete initial interface. -/
theorem amalgamate (objects : List VObject) (ready : Ready objects)
    {left right : VEnv} {leftDs rightDs : List VDecl}
    (hl : SafeAdmission.History (FiniteCertificates.environment objects) leftDs left)
    (hr : SafeAdmission.History (FiniteCertificates.environment objects) rightDs right) :
    ∃ (ρ : Equiv.Perm Lean.Name) (merged : VEnv) (ds : List VDecl),
      AdmissionRenaming.FixesPolicy ρ ∧
      (∀ n ∈ FiniteRenaming.support objects, ρ n = n) ∧
      SafeAdmission.History (FiniteCertificates.environment objects) ds merged ∧
      left ≤ merged ∧ ConstantRenaming.Maps ρ right merged := by
  have regular := regular_history ready.protected_present hr
  have hfresh := history_fresh hr regular
  obtain ⟨entries, leftObjects, _, _, he⟩ := AdmissionHistory.complete hl
  have hp : ∀ n ∈ (newNames rightDs).toFinset, n ∉ AdmissionRenaming.protectedNames := by
    intro n hn hm
    obtain ⟨ci, hc⟩ := ready.protected_present n hm
    have hf := hfresh n (List.mem_toFinset.mp hn)
    simp [hf] at hc
  have hi : ∀ n ∈ (newNames rightDs).toFinset, n ∉ FiniteRenaming.support objects := by
    intro n hn hm
    obtain ⟨ci, hc⟩ := ready.support_present n hm
    have hf := hfresh n (List.mem_toFinset.mp hn)
    simp [hf] at hc
  obtain ⟨ρ, hpolicy, hinterface, havoid, hsuffix⟩ := FiniteRenaming.exists_permutation objects
    (newNames rightDs).toFinset (FiniteRenaming.support leftObjects).toFinset hp hi
  have hrec : ∀ d ∈ rightDs, AdmissionRenaming.RespectsRecursors ρ d := by
    intro d hd
    cases d with
    | induct block =>
      intro t ht
      apply hsuffix
      · apply List.mem_toFinset.mpr
        exact List.mem_flatMap.mpr ⟨_, hd, List.mem_flatMap.mpr
          ⟨t, ht, by simp⟩⟩
      · apply List.mem_toFinset.mpr
        exact List.mem_flatMap.mpr ⟨_, hd, List.mem_flatMap.mpr
          ⟨t, ht, by simp⟩⟩
    | _ => trivial
  have renamed := FiniteRenaming.history ρ objects hpolicy hinterface hr hrec
  have hregular := regular_history ready.protected_present renamed
  have hnew : ∀ n ∈ newNames (rightDs.map (AdmissionRenaming.declaration ρ)),
      left.constants n = none := by
    intro n hn
    rw [newNames_rename ρ rightDs hrec] at hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    have ha := havoid m (List.mem_toFinset.mpr hm)
    rw [← he]
    change FiniteCertificates.lookupConstant leftObjects (ρ m) = none
    cases hc : FiniteCertificates.lookupConstant leftObjects (ρ m) with
    | none => rfl
    | some ci => exact False.elim (ha (List.mem_toFinset.mpr (lookup_support hc)))
  obtain ⟨merged, replayed, hle⟩ := history_replay renamed hregular hl.monotone hnew
  refine ⟨ρ, merged, _, hpolicy, hinterface, append hl replayed, replayed.monotone, ?_⟩
  exact ⟨fun hc => hle.constants ((ConstantRenaming.maps ρ right).constants hc),
    fun hd => hle.defeqs ((ConstantRenaming.maps ρ right).equations hd)⟩

end VibeMath.Research.HistoryAmalgamation
