import Research.InductiveSourceRenaming
import Research.FiniteInterfaceRenaming
import Research.MutualHeaderPrefixes

/-! Global-name permutations commute with complete mutual motive and minor
generation, including the exact resulting recursor header syntax. -/

open Lean4Lean

namespace VibeMath.Research.InductiveRenaming

open ConstantRenaming MutualHeaders

/-- Rename the family interface used by the motive telescope. -/
def motiveFamily (ρ : Lean.Name → Lean.Name) (f : MutualRecursors.Family) : MutualRecursors.Family :=
  ⟨ρ f.name, f.indices.map (expr ρ), expr ρ f.expr, f.level⟩

variable (ρ : Equiv.Perm Lean.Name)

theorem indexed_name (f : Indexed) : (indexed ρ f).name = ρ f.name := rfl
theorem indexed_indices (f : Indexed) : (indexed ρ f).indices = f.indices.map (expr ρ) := rfl
theorem constructor_index (c : Constructor) : (constructor ρ c).familyIndex = c.familyIndex := rfl
theorem constructor_type (c : Constructor) : (constructor ρ c).type = expr ρ c.type := rfl

theorem signature (f : Indexed) (depth : Nat) :
    (indexed ρ f).signature depth = RecursiveRenaming.family ρ (f.signature depth) := by
  simp only [Indexed.signature, indexed, RecursiveRenaming.family, List.length_map,
    List.map_map, Function.comp_def, ConstantRenaming.liftN]

theorem indexed_family (f : Indexed) :
    (indexed ρ f).family = motiveFamily ρ f.family := by
  simp only [Indexed.family, indexed, motiveFamily, DependentRenaming.apply, expr]

theorem constructor_term (c : Constructor) (f : Indexed) (depth : Nat) :
    (constructor ρ c).term (indexed ρ f) depth = expr ρ (c.term f depth) := by
  simp only [Constructor.term, constructor, indexed, DependentRenaming.apply, expr,
    List.map_map, Function.comp_def, ConstantRenaming.liftN]

theorem family_motive (f : MutualRecursors.Family) (v : VLevel) (depth : Nat) :
    (motiveFamily ρ f).motive v depth = expr ρ (f.motive v depth) := by
  simp only [MutualRecursors.Family.motive, motiveFamily, DependentRenaming.motiveType,
    DependentRenaming.lift, ConstantRenaming.liftN]

theorem motives (fs : List MutualRecursors.Family) (v : VLevel) (depth : Nat) :
    MutualRecursors.motives v (fs.map (motiveFamily ρ)) depth =
      (MutualRecursors.motives v fs depth).map (expr ρ) := by
  induction fs generalizing depth <;>
    simp only [List.map_nil, List.map_cons, MutualRecursors.motives, family_motive, *]

theorem motive_table (fs : List MutualRecursors.Family) :
    MutualRecursors.motiveTable (fs.map (motiveFamily ρ)) =
      RecursiveRenaming.table ρ (MutualRecursors.motiveTable fs) := by
  induction fs <;> simp only [List.map_nil, List.map_cons, MutualRecursors.motiveTable,
    RecursiveRenaming.table, motiveFamily, List.length_map, expr, *]

theorem motive_domains (fs : List Indexed) (v : VLevel) :
    motiveDomains (fs.map (indexed ρ)) v = (motiveDomains fs v).map (expr ρ) := by
  simp only [motiveDomains, List.map_map, Function.comp_def, indexed_family]
  simpa only [List.map_map, Function.comp_def] using motives ρ (fs.map Indexed.family) v 0

theorem header_table (fs : List Indexed) :
    table (fs.map (indexed ρ)) = RecursiveRenaming.table ρ (table fs) := by
  simp only [table, List.map_map, Function.comp_def, indexed_family]
  simpa only [List.map_map, Function.comp_def] using motive_table ρ (fs.map Indexed.family)

theorem plan_for {fs : List Indexed} {c : Constructor} {f : Indexed} {p : DependentMinors.Plan}
    (h : planFor fs c f = some p) :
    planFor (fs.map (indexed ρ)) (constructor ρ c) (indexed ρ f) = some (RecursiveRenaming.plan ρ p) := by
  have hg := RecursiveRenaming.finite_generate ρ h
  simpa only [planFor, header_table, List.length_map, List.map_map, Function.comp_def,
    signature, indexed_name, constructor_type, ConstantRenaming.liftN] using hg

theorem minor {fs : List Indexed} {c : Constructor} {A : VExpr} (h : MutualHeaders.minor fs c = some A) :
    MutualHeaders.minor (fs.map (indexed ρ)) (constructor ρ c) = some (expr ρ A) := by
  obtain ⟨f, hf, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp htail
  cases he
  simp only [MutualHeaders.minor, constructor_index, List.getElem?_map, hf, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, plan_for ρ hp, header_table, RecursiveRenaming.motive,
    RecursiveRenaming.interface, indexed_name, Equiv.symm_apply_apply, List.length_map,
    constructor_term, RecursiveRenaming.plan_minor]

theorem minors {fs : List Indexed} {cs : List Constructor} {types : List VExpr}
    (h : MutualHeaders.minors fs cs = some types) :
    MutualHeaders.minors (fs.map (indexed ρ)) (cs.map (constructor ρ)) = some (types.map (expr ρ)) := by
  induction cs generalizing types with
  | nil => cases h; rfl
  | cons c cs ih =>
    obtain ⟨A, hA, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    simp only [List.map_cons, MutualHeaders.minors, minor ρ hA, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ih hr]

theorem result_type (fs : List Indexed) (f : Indexed) :
    resultType (fs.map (indexed ρ)) (indexed ρ f) = expr ρ (resultType fs f) := by
  simp only [resultType, List.length_map, signature, header_table, RecursiveRenaming.motive,
    RecursiveRenaming.interface, indexed_name, indexed_indices, Equiv.symm_apply_apply, DependentRenaming.recursorType,
    DependentRenaming.lift, RecursiveRenaming.family_expr]

theorem header (fs : List Indexed) (v : VLevel) (f : Indexed) (types : List VExpr) :
    MutualHeaders.header (fs.map (indexed ρ)) v (indexed ρ f) (types.map (expr ρ)) =
      expr ρ (MutualHeaders.header fs v f types) := by
  simp only [MutualHeaders.header, motive_domains, result_type, DependentRenaming.foralls,
    RecursiveRenaming.hypotheses]

theorem minor_domains (types : List VExpr) (depth : Nat) :
    MinorTelescopes.domains (types.map (expr ρ)) depth =
      (MinorTelescopes.domains types depth).map (expr ρ) := by
  induction types generalizing depth <;>
    simp only [MinorTelescopes.domains, List.map_nil, List.map_cons, ConstantRenaming.liftN, *]

theorem prefix_domains (fs : List Indexed) (v : VLevel) (types : List VExpr) :
    prefixDomains (fs.map (indexed ρ)) v (types.map (expr ρ)) =
      (prefixDomains fs v types).map (expr ρ) := by
  simp only [prefixDomains, motive_domains, minor_domains, List.map_append]

end VibeMath.Research.InductiveRenaming
