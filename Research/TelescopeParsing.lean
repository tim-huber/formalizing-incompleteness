import Research.FreshParameters

/-! Lossless parsing of normalized declaration telescopes. These functions inspect
literal binders; normalization and conversion of parameter domains are separate.
Every accepted prefix reconstructs its complete original expression exactly.
-/

open Lean4Lean

namespace VibeMath.Research.TelescopeParsing

open DependentTelescope

/-- All outer dependent domains and the final non-forall result. -/
def telescope : VExpr → List VExpr × VExpr
  | .forallE A B => let p := telescope B; (A :: p.1, p.2)
  | e => ([], e)

theorem telescope_sound (e : VExpr) :
    foralls (telescope e).1 (telescope e).2 = e := by
  induction e <;> simp [telescope, foralls, *]

theorem telescope_foralls (ds : List VExpr) (B : VExpr) :
    telescope (foralls ds B) = (ds ++ (telescope B).1, (telescope B).2) := by
  induction ds <;> simp [foralls, telescope, *]

/-- Split exactly the requested number of binders, failing when there are too few. -/
def splitPrefix (n : Nat) (e : VExpr) : Option (List VExpr × VExpr) :=
  let p := telescope e
  if n ≤ p.1.length then some (p.1.take n, foralls (p.1.drop n) p.2) else none

theorem prefix_sound {n : Nat} {e : VExpr} {p : List VExpr × VExpr}
    (h : splitPrefix n e = some p) : p.1.length = n ∧ foralls p.1 p.2 = e := by
  unfold splitPrefix at h
  dsimp only at h
  split_ifs at h with hn
  · cases h
    exact ⟨by simp [List.length_take, Nat.min_eq_left hn], by
      rw [← foralls_append, List.take_append_drop, telescope_sound]⟩

theorem prefix_foralls (ds : List VExpr) (B : VExpr) :
    splitPrefix ds.length (foralls ds B) = some (ds, B) := by
  simp [splitPrefix, telescope_foralls, telescope_sound]

/-- Remove a shared parameter telescope only when every domain agrees literally. -/
def strip (parameters : List VExpr) (e : VExpr) : Option VExpr := do
  let p ← splitPrefix parameters.length e
  if p.1 = parameters then some p.2 else none

theorem strip_iff (parameters : List VExpr) (e B : VExpr) :
    strip parameters e = some B ↔ e = foralls parameters B := by
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with he
    · cases h
      simpa only [he] using (prefix_sound hp).2.symm
  · rintro rfl
    simp [strip, prefix_foralls]

/-- Read all index binders and require the final result to be a sort. -/
def signature (e : VExpr) : Option (List VExpr × VLevel) :=
  match telescope e with
  | (ds, .sort u) => some (ds, u)
  | _ => none

theorem signature_iff (e : VExpr) (ds : List VExpr) (u : VLevel) :
    signature e = some (ds, u) ↔ e = foralls ds (.sort u) := by
  constructor
  · intro h
    have hs := telescope_sound e
    unfold signature at h
    cases hp : telescope e with
    | mk xs tail =>
      rw [hp] at h hs
      cases tail <;> cases h
      exact hs.symm
  · rintro rfl
    simp [signature, telescope_foralls, telescope]

/-- Prefix parsing transports ordinary source typing to the exact residual telescope. -/
theorem strip_typed {env : VEnv} {U : Nat} {Γ parameters : List VExpr} {e B : VExpr}
    (henv : env.Ordered) (he : env.IsType U Γ e) (h : strip parameters e = some B) :
    WellFormed env U Γ parameters ∧ env.IsType U (context Γ parameters) B := by
  rw [strip_iff] at h
  exact foralls_inversion henv (h ▸ he)

end VibeMath.Research.TelescopeParsing
