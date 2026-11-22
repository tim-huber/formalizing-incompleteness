import Research.InductiveSourceRenaming
import Research.RecursiveTermRenaming
import Research.InductivePermissions

/-! Renaming preserves certified constructor shapes and both elimination flags. -/

open Lean4Lean

namespace VibeMath.Research.InductiveRenaming

open ConstantRenaming InductiveFieldCertificates InductiveElimination InductivePermissions

/-- Field universes stay fixed; all extracted constructor result arguments are renamed. -/
def shape (ρ : Lean.Name → Lean.Name) (s : Shape) : Shape := (s.1, s.2.map (expr ρ))

/-- Rename the source shapes while retaining the computed elimination flags. -/
def metadata (ρ : Lean.Name → Lean.Name) (m : Metadata) : Metadata := (m.1.map (shape ρ), m.2)

variable (ρ : Equiv.Perm Lean.Name)

theorem fields_typed {env : VEnv} {U : Nat} {Γ ds : List VExpr} {us : List VLevel}
    (h : FieldSorts env U Γ ds us) :
    FieldSorts (environment ρ env) U (Γ.map (expr ρ)) (ds.map (expr ρ)) us := by
  induction ds generalizing Γ us with
  | nil => cases us <;> trivial
  | cons A ds ih =>
    cases us with
    | nil => contradiction
    | cons u us => exact ⟨typing ρ (maps ρ env) h.1, ih h.2⟩

theorem source_shape {env : VEnv} {U : Nat} {Γ : List VExpr} {B : VExpr} {s : Shape}
    (h : SourceShape env U Γ B s) :
    SourceShape (environment ρ env) U (Γ.map (expr ρ)) (expr ρ B) (shape ρ s) := by
  obtain ⟨ds, target, hb, hs, ha⟩ := h
  refine ⟨ds.map (expr ρ), RecursiveRenaming.spine ρ target, ?_, fields_typed ρ hs, ?_⟩
  · rw [hb, DependentRenaming.foralls, RecursiveRenaming.spine_expr]
  · exact congrArg (List.map (expr ρ)) ha

theorem contains_expr (args : List VExpr) (e : VExpr) :
    (args.map (expr ρ)).contains (expr ρ e) = args.contains e := by
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_map, (RecursiveRenaming.expr_injective ρ).eq_iff]

theorem fields_in_result (us : List VLevel) (args : List VExpr) :
    fieldsInResult us (args.map (expr ρ)) = fieldsInResult us args := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have hc := contains_expr ρ args (.bvar us.length)
    simp only [expr] at hc
    simp only [fieldsInResult, hc, ih]

theorem large_eliminator (u : VLevel) (n : Nat) (ss : List Shape) :
    largeEliminator u n (ss.map (shape ρ)) = largeEliminator u n ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    cases ss <;> simp [largeEliminator, shape, fields_in_result]

theorem k_target (u : VLevel) (n : Nat) (ss : List Shape) :
    kTarget u n (ss.map (shape ρ)) = kTarget u n ss := by
  simp only [kTarget, List.map_map, Function.comp_def, shape]

theorem validated {env : VEnv} {U : Nat} {b : InductiveSourceParser.Block} {m : Metadata}
    (h : Validated env U b m) : Validated (environment ρ env) U (block ρ b) (metadata ρ m) := by
  obtain ⟨first, hf, hu, hs, hb, hl, hk⟩ := h
  refine ⟨group ρ first, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [block, List.head?_map, hf, Option.map_some]
  · intro g hg
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hg
    exact hu original ho
  · have hflat : (block ρ b).2.flatMap Prod.snd = (b.2.flatMap Prod.snd).map (constructor ρ) := by
      simp only [block, group, List.flatMap_map, List.map_flatMap]
    rw [hflat]
    change List.Forall₂ _ _ (m.1.map (shape ρ))
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply hs.imp
    intro c s hshape
    simpa only [block, constructor, DependentRenaming.context, List.map_nil] using source_shape ρ hshape
  · intro s hmem
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hmem
    exact hb original ho
  · simpa only [metadata, block, group, indexed, List.length_map, large_eliminator] using hl
  · simpa only [metadata, block, group, indexed, List.length_map, k_target] using hk

end VibeMath.Research.InductiveRenaming
