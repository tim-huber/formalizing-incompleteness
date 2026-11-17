import Research.NameCoding
import Research.FinitePermutation

/-!
# Fresh names that preserve generated suffixes

All private names receive the same fresh namespace prefix. A finite injection
on the private names and fixed interface extends to a genuine permutation.
Thus `T` and `T.rec` move together, without requiring every global name to move.
-/

namespace VibeMath.Research.StructuredFreshNames

open NameCoding

/-- Add a namespace consisting of `depth` numeric components to the front of a name. -/
def qualify (depth : Nat) (n : Lean.Name) : Lean.Name :=
  ofParts (parts n ++ List.replicate depth (.inr 0))

@[simp] theorem prefix_str (depth : Nat) (n : Lean.Name) (s : String) :
    qualify depth (.str n s) = .str (qualify depth n) s := by
  simp [qualify, parts, ofParts]

theorem prefix_injective (depth : Nat) : Function.Injective (qualify depth) := by
  intro n m h
  have h' := congrArg parts h
  simp only [qualify, parts_ofParts] at h'
  exact nameEquivalence.injective (List.append_cancel_right h')

/-- A shared prefix can avoid a finite set for every original name at once. -/
theorem exists_prefix (avoid : Finset Lean.Name) :
    ∃ depth, ∀ n, qualify depth n ∉ avoid := by
  let depth := avoid.sup (fun n => (parts n).length) + 1
  refine ⟨depth, fun n hn => ?_⟩
  have h := Finset.le_sup (f := fun n => (parts n).length) hn
  simp only [qualify, parts_ofParts, List.length_append, List.length_replicate] at h
  dsimp [depth] at h
  omega

/-- Move private names away from clashes while fixing the interface and preserving
string suffixes whenever both the original name and its derived name are private. -/
theorem exists_permutation (privateNames interface avoid : Finset Lean.Name)
    (disjoint : ∀ n ∈ privateNames, n ∉ interface) :
    ∃ ρ : Equiv.Perm Lean.Name,
      (∀ n ∈ interface, ρ n = n) ∧
      (∀ n ∈ privateNames, ρ n ∉ avoid) ∧
      (∀ n s, n ∈ privateNames → .str n s ∈ privateNames →
        ρ (.str n s) = .str (ρ n) s) := by
  classical
  obtain ⟨depth, hfresh⟩ := exists_prefix (interface ∪ avoid)
  let f (n : Lean.Name) := if n ∈ privateNames then qualify depth n else n
  have hfinj : Function.Injective (fun n : ↥(privateNames ∪ interface) => f n) := by
    intro n m he
    apply Subtype.ext
    dsimp [f] at he
    split at he <;> split at he
    · exact prefix_injective depth he
    · rename_i hn hm
      have hmI := (Finset.mem_union.mp m.property).resolve_left hm
      exact False.elim (hfresh n (he ▸ Finset.mem_union_left avoid hmI))
    · rename_i hn hm
      have hnI := (Finset.mem_union.mp n.property).resolve_left hn
      exact False.elim (hfresh m (he.symm ▸ Finset.mem_union_left avoid hnI))
    · exact he
  obtain ⟨ρ, hρ⟩ := FinitePermutation.extend
    (fun n : ↥(privateNames ∪ interface) => (n : Lean.Name))
    (fun n : ↥(privateNames ∪ interface) => f n) Subtype.val_injective hfinj
  have hp : ∀ n ∈ privateNames, ρ n = qualify depth n := by
    intro n hn
    simpa [f, hn] using hρ ⟨n, Finset.mem_union_left interface hn⟩
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro n hn
    have hnp : n ∉ privateNames := fun hp => disjoint n hp hn
    simpa [f, hnp] using hρ ⟨n, Finset.mem_union_right privateNames hn⟩
  · intro n hn ha
    exact hfresh n (Finset.mem_union_right interface (hp n hn ▸ ha))
  · intro n s hn hs
    rw [hp n hn, hp (.str n s) hs, prefix_str]

end VibeMath.Research.StructuredFreshNames
