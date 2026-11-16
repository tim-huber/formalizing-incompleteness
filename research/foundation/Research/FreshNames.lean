import Research.AdmissionRenaming

/-!
There are enough global names to move any finite collection of private names
away from any finite set of clashes, while fixing a supplied finite interface.
The construction uses a finite succession of swaps, hence a genuine permutation.
-/

namespace VibeMath.Research.FreshNames

/-- A finite private namespace can be moved while preserving its public interface. -/
theorem exists_permutation {α : Type*} [Infinite α]
    (privateNames interface avoid : Finset α)
    (disjoint : ∀ n ∈ privateNames, n ∉ interface) :
    ∃ ρ : Equiv.Perm α, (∀ n ∈ interface, ρ n = n) ∧
      ∀ n ∈ privateNames, ρ n ∉ avoid := by
  classical
  induction privateNames using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ρ, hfix, hfresh⟩ := ih (fun n hn => disjoint n (Finset.mem_insert_of_mem hn))
    have haI : a ∉ interface := disjoint a (Finset.mem_insert_self _ _)
    have hρaI : ρ a ∉ interface := by
      intro h
      have he : ρ a = a := ρ.injective (hfix (ρ a) h)
      exact haI (he ▸ h)
    obtain ⟨b, hb⟩ := (avoid ∪ interface ∪ s.image ρ).exists_notMem
    simp only [Finset.mem_union, not_or] at hb
    refine ⟨ρ.trans (Equiv.swap (ρ a) b), ?_, ?_⟩
    · intro n hn
      change Equiv.swap (ρ a) b (ρ n) = n
      rw [hfix n hn]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro he; exact hρaI (he ▸ hn)
      · intro he; exact hb.1.2 (he ▸ hn)
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · simpa using hb.1.1
      · have hna : ρ n ≠ ρ a := fun he => ha (ρ.injective he ▸ hn)
        have hnb : ρ n ≠ b := by
          intro he
          exact hb.2 (he ▸ Finset.mem_image.mpr ⟨n, hn, rfl⟩)
        change Equiv.swap (ρ a) b (ρ n) ∉ avoid
        rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
        exact hfresh n hn

theorem global_names_infinite : Infinite Lean.Name :=
  Infinite.of_injective (fun n : Nat => Lean.Name.num .anonymous n)
    (by intro n m h; cases h; rfl)

theorem exists_policy_permutation (privateNames avoid : Finset Lean.Name)
    (disjoint : ∀ n ∈ privateNames, n ∉ AdmissionRenaming.protectedNames) :
    ∃ ρ : Equiv.Perm Lean.Name, AdmissionRenaming.FixesPolicy ρ ∧
      ∀ n ∈ privateNames, ρ n ∉ avoid := by
  let := global_names_infinite
  obtain ⟨ρ, hf, ha⟩ := exists_permutation privateNames
    AdmissionRenaming.protectedNames.toFinset avoid (by simpa using disjoint)
  exact ⟨ρ, fun n hn => hf n (by simpa using hn), ha⟩

end VibeMath.Research.FreshNames
