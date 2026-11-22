import Research.InductiveFieldCertificates
import Research.InductiveSourceParser

/-! Validate all constructor metadata and derive elimination permissions for a
complete normalized source block. Uniform mutual result universes and every
constructor-field universe bound are checked before the flags are produced.
-/

open Lean4Lean

namespace VibeMath.Research.InductivePermissions

open DependentTelescope InductiveSourceParser InductiveFieldCertificates InductiveElimination

/-- One exact field-sort certificate list for each source constructor. -/
abbrev Certificate := List (List InductiveFieldCertificates.Certificate)

/-- The source-derived constructor shapes and the computed large-elimination and K flags. -/
abbrev Metadata := List Shape × Bool × Bool

/-- Check one metadata entry for each actual source constructor, in source order. -/
def collect (objects : List VObject) (U : Nat) (Γ : List VExpr) :
    List MutualHeaders.Constructor → Certificate → Option (List Shape)
  | [], [] => some []
  | c :: cs, proof :: proofs => do
    let shape ← metadata objects U Γ c.type proof
    let rest ← collect objects U Γ cs proofs
    return shape :: rest
  | _, _ => none

theorem collect_sound {objects : List VObject} {U : Nat} {Γ : List VExpr}
    {cs : List MutualHeaders.Constructor} {proofs : Certificate} {shapes : List Shape}
    (h : collect objects U Γ cs proofs = some shapes) :
    List.Forall₂ (fun c shape => SourceShape (FiniteCertificates.environment objects) U Γ c.type shape) cs shapes := by
  induction cs generalizing proofs shapes with
  | nil => cases proofs <;> cases h; exact .nil
  | cons c cs ih =>
    cases proofs with
    | nil => cases h
    | cons proof proofs =>
      obtain ⟨shape, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest, hr, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .cons (metadata_sound hs) (ih hr)

theorem collect_complete {objects : List VObject} {U : Nat} {Γ : List VExpr}
    {cs : List MutualHeaders.Constructor} {shapes : List Shape}
    (h : List.Forall₂ (fun c shape => SourceShape (FiniteCertificates.environment objects) U Γ c.type shape) cs shapes) :
    ∃ proofs, collect objects U Γ cs proofs = some shapes := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons h _ ih =>
    obtain ⟨proof, hp⟩ := metadata_complete h
    obtain ⟨proofs, hps⟩ := ih
    exact ⟨proof :: proofs, by simp [collect, hp, hps]⟩

/-- Compare all mutual-family result levels with the first family's level. -/
def uniform (result : VLevel) (gs : List Group) : Bool :=
  gs.all fun g => LevelDecision.check g.1.level result

theorem uniform_iff (result : VLevel) (gs : List Group) :
    uniform result gs = true ↔ ∀ g ∈ gs, g.1.level ≈ result := by
  simp [uniform, LevelDecision.check_iff]

/-- Validate every source shape and universe constraint, then derive both elimination flags. -/
def validate (objects : List VObject) (U : Nat) (b : Block) (proofs : Certificate) : Option Metadata := do
  let first ← b.2.head?
  let shapes ← collect objects U (context [] b.1) (b.2.flatMap Prod.snd) proofs
  if uniform first.1.level b.2 && shapes.all (bounds first.1.level) then
    some (shapes, largeEliminator first.1.level b.2.length shapes, kTarget first.1.level b.2.length shapes)
  else none

/-- The exact semantic constraints witnessed by successful whole-block metadata checking. -/
def Validated (env : VEnv) (U : Nat) (b : Block) (m : Metadata) : Prop :=
  ∃ first : Group, b.2.head? = some first ∧
    (∀ g ∈ b.2, g.1.level ≈ first.1.level) ∧
    List.Forall₂ (fun c shape => SourceShape env U (context [] b.1) c.type shape) (b.2.flatMap Prod.snd) m.1 ∧
    (∀ shape ∈ m.1, ∀ u ∈ shape.1, first.1.level ≈ .zero ∨ u ≤ first.1.level) ∧
    m.2.1 = largeEliminator first.1.level b.2.length m.1 ∧
    m.2.2 = kTarget first.1.level b.2.length m.1

/-- The returned flags belong to this exact source block and its correctly typed fields. -/
theorem validate_sound {objects : List VObject} {U : Nat} {b : Block} {proofs : Certificate} {m : Metadata}
    (h : validate objects U b proofs = some m) : Validated (FiniteCertificates.environment objects) U b m := by
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨shapes, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  cases h
  obtain ⟨hu, hb⟩ := Bool.and_eq_true_iff.mp hc
  exact ⟨first, hf, (uniform_iff ..).mp hu, collect_sound hs,
    fun shape hm => (bounds_iff ..).mp (List.all_eq_true.mp hb shape hm), rfl, rfl⟩

/-- Every true source-shape and universe constraint has accepted finite certificates. -/
theorem validate_complete {objects : List VObject} {U : Nat} {b : Block} {m : Metadata}
    (h : Validated (FiniteCertificates.environment objects) U b m) :
    ∃ proofs, validate objects U b proofs = some m := by
  obtain ⟨first, hf, hu, hs, hb, hl, hk⟩ := h
  obtain ⟨proofs, hp⟩ := collect_complete hs
  have hun := (uniform_iff ..).mpr hu
  have hbound : m.1.all (bounds first.1.level) = true :=
    List.all_eq_true.mpr (fun shape hm => (bounds_iff ..).mpr (hb shape hm))
  refine ⟨proofs, ?_⟩
  simp [validate, hf, hp, hun, hbound, ← hl, ← hk]

theorem validate_iff (objects : List VObject) (U : Nat) (b : Block) (m : Metadata) :
    (∃ proofs, validate objects U b proofs = some m) ↔ Validated (FiniteCertificates.environment objects) U b m :=
  ⟨fun ⟨_, h⟩ => validate_sound h, validate_complete⟩

/-- A true large-elimination flag has the proved semantic nonzero/empty/singleton justification. -/
theorem Validated.large {env : VEnv} {U : Nat} {b : Block} {m : Metadata}
    (h : Validated env U b m) (hl : m.2.1 = true) :
    ∃ first : Group, b.2.head? = some first ∧ LargeAllowed first.1.level b.2.length m.1 := by
  obtain ⟨first, hf, _, _, _, he, _⟩ := h
  exact ⟨first, hf, (largeEliminator_iff ..).mp (he ▸ hl)⟩

end VibeMath.Research.InductivePermissions
