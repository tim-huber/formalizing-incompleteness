import Research.MutualHeaderRenaming
import Research.MutualRecursorHeaders

/-! Renaming a complete mutual block preserves every generated computation
equation, including the recursor applications and closure over all binders. -/

open Lean4Lean

namespace VibeMath.Research.InductiveRenaming

open ConstantRenaming MutualHeaders MutualEquations

/-- Rename an explicit recursor constant without changing its universe arguments. -/
def recursor (ρ : Lean.Name → Lean.Name) (r : Recursor) : Recursor := (ρ r.1, r.2)

/-- Rename the source family and its associated recursor together. -/
def entry (ρ : Lean.Name → Lean.Name) (e : Entry) : Entry := (indexed ρ e.1, recursor ρ e.2)

variable (ρ : Equiv.Perm Lean.Name)

theorem families (es : List Entry) :
    MutualEquations.families (es.map (entry ρ)) = (MutualEquations.families es).map (indexed ρ) := by
  simp only [MutualEquations.families, entry, List.map_map, Function.comp_def]

theorem recursor_term (f : Indexed) (r : Recursor) :
    (recursor ρ r).term (indexed ρ f) = expr ρ (r.term f) := by
  simp only [Recursor.term, recursor, indexed, DependentRenaming.apply, expr]

theorem recursor_application (fs : List Indexed) (v : VLevel) (types : List VExpr) (f : Indexed)
    (r : Recursor) :
    recursorTerm (fs.map (indexed ρ)) v (types.map (expr ρ)) (indexed ρ f) (recursor ρ r) =
      expr ρ (recursorTerm fs v types f r) := by
  simp only [recursorTerm, prefix_domains, recursor_term, DependentRenaming.applyFresh]

theorem recursor_table (es : List Entry) (v : VLevel) (types : List VExpr) :
    recursorTable (es.map (entry ρ)) v (types.map (expr ρ)) =
      RecursiveRenaming.table ρ (recursorTable es v types) := by
  simp only [recursorTable, families, List.map_map, Function.comp_def, entry,
    recursor_application, indexed_name, RecursiveRenaming.table, expr]

theorem interfaces (es : List Entry) (v : VLevel) (types : List VExpr) :
    MutualEquations.interfaces (es.map (entry ρ)) v (types.map (expr ρ)) =
      RecursiveRenaming.table ρ (MutualEquations.interfaces es v types) := by
  simp only [MutualEquations.interfaces, families, header_table, List.length_map, recursor_table,
    RecursiveRenaming.bind_interfaces]

theorem equation_plan {es : List Entry} {v : VLevel} {types : List VExpr} {c : Constructor}
    {f : Indexed} {p : DependentMinors.Plan} (h : MutualEquations.plan es v types c f = some p) :
    MutualEquations.plan (es.map (entry ρ)) v (types.map (expr ρ)) (constructor ρ c) (indexed ρ f) =
      some (RecursiveRenaming.plan ρ p) := by
  have hg := RecursiveRenaming.finite_generate ρ h
  simpa only [MutualEquations.plan, interfaces, families, List.length_map, List.map_map,
    Function.comp_def, signature, indexed_name, constructor_type, ConstantRenaming.liftN] using hg

theorem equation_body {es : List Entry} {v : VLevel} {types : List VExpr} {c : Constructor}
    {branch : Nat} {b : GeneratedEquations.Body} (h : MutualEquations.equation es v types c branch = some b) :
    MutualEquations.equation (es.map (entry ρ)) v (types.map (expr ρ)) (constructor ρ c) branch =
      some (RecursiveRenaming.body ρ b) := by
  obtain ⟨f, hf, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp htail
  cases he
  simp only [MutualEquations.equation, families, constructor_index, List.getElem?_map, hf,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, equation_plan ρ hp, interfaces,
    RecursiveRenaming.motive, RecursiveRenaming.recursor, RecursiveRenaming.interface,
    indexed_name, Equiv.symm_apply_apply, List.length_map, constructor_term,
    RecursiveRenaming.plan_equation, expr]

theorem equation_bodies {es : List Entry} {v : VLevel} {types : List VExpr} {cs : List Constructor}
    {bs : List GeneratedEquations.Body} (h : bodies es v types cs = some bs) :
    bodies (es.map (entry ρ)) v (types.map (expr ρ)) (cs.map (constructor ρ)) =
      some (bs.map (RecursiveRenaming.body ρ)) := by
  induction cs generalizing bs with
  | nil => cases h; rfl
  | cons c cs ih =>
    obtain ⟨b, hb, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, he⟩ := Option.bind_eq_some_iff.mp htail
    cases he
    simp only [List.map_cons, bodies, List.length_map, equation_body ρ hb,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, ih hr]

theorem close (U : Nat) (ds : List VExpr) (b : GeneratedEquations.Body) :
    MutualEquations.close U (ds.map (expr ρ)) (RecursiveRenaming.body ρ b) =
      ConstantRenaming.equation ρ (MutualEquations.close U ds b) := by
  simp only [MutualEquations.close, RecursiveRenaming.body, ConstantRenaming.equation,
    DependentRenaming.lambdas, DependentRenaming.foralls]

theorem generate_equations {es : List Entry} {v : VLevel} {cs : List Constructor} {ps : List VExpr}
    {U : Nat} {eqs : List VDefEq} (h : MutualEquations.generate es v cs ps U = some eqs) :
    MutualEquations.generate (es.map (entry ρ)) v (cs.map (constructor ρ)) (ps.map (expr ρ)) U =
      some (eqs.map (ConstantRenaming.equation ρ)) := by
  obtain ⟨types, ht, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp htail
  cases he
  simp only [MutualEquations.generate, families, minors ρ ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    equation_bodies ρ hb, prefix_domains, ← List.map_append, List.map_map, Function.comp_def, close]

theorem recursor_headers (es : List Entry) (v : VLevel) (types ps : List VExpr) (U : Nat) :
    recursorHeaders (es.map (entry ρ)) v (types.map (expr ρ)) (ps.map (expr ρ)) U =
      (recursorHeaders es v types ps U).map (fun h => (ρ h.1, constant ρ h.2)) := by
  simp only [recursorHeaders, families, List.map_map, Function.comp_def, entry, recursor,
    header, constant, DependentRenaming.foralls]

end VibeMath.Research.InductiveRenaming
