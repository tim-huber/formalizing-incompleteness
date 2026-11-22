import Research.MutualEquationGeneration

/-! Typed finite recursor interfaces selected by declared family names. -/

open Lean4Lean

namespace VibeMath.Research

namespace FiniteConstructorPlans

theorem lookup_of_mem {t : Table} (hn : (t.map Prod.fst).Nodup)
    {name : Lean.Name} {data : VExpr × VExpr} (hm : (name, data) ∈ t) :
    lookup t name = some data := by
  induction t with
  | nil => simp at hm
  | cons entry t ih =>
    rcases entry with ⟨key, pair⟩
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      simp only [lookup, ite_true]
    · have hne : name ≠ key := by
        intro h
        exact hnot (h ▸ List.mem_map.mpr ⟨(name, data), hm, rfl⟩)
      simp only [lookup, ite_eq_right hne]
      exact ih htail hm

end FiniteConstructorPlans

namespace MutualHeaders

theorem table_present (fs : List Indexed) {f : Indexed} (hf : f ∈ fs) :
    ∃ data, FiniteConstructorPlans.lookup (table fs) f.name = some data := by
  induction fs with
  | nil => simp at hf
  | cons g fs ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨(.bvar fs.length, .sort .zero), by
        simp [table, MutualRecursors.motiveTable, FiniteConstructorPlans.lookup, Indexed.family]⟩
    · by_cases hname : f.name = g.name
      · exact ⟨(.bvar fs.length, .sort .zero), by
          simp [table, MutualRecursors.motiveTable, FiniteConstructorPlans.lookup, Indexed.family, hname]⟩
      · obtain ⟨data, hd⟩ := ih hf
        exact ⟨data, by simpa only [table, List.map_cons, MutualRecursors.motiveTable,
          Indexed.family, FiniteConstructorPlans.lookup, ite_eq_right hname] using hd⟩

end MutualHeaders

namespace MutualEquations

open MutualHeaders DependentTelescope DependentArguments

/-- The table retrieves the actual recursor application attached to this declared family. -/
theorem recursorTable_lookup (entries : List Entry) (v : VLevel) (types : List VExpr)
    (hn : ((families entries).map Indexed.name).Nodup) {f : Indexed} {r : Recursor}
    (he : (f, r) ∈ entries) :
    FiniteConstructorPlans.lookup (recursorTable entries v types) f.name =
      some (.sort .zero, recursorTerm (families entries) v types f r) := by
  apply FiniteConstructorPlans.lookup_of_mem
  · simpa only [recursorTable, families, List.map_map, Function.comp_def] using hn
  · exact List.mem_map.mpr ⟨(f, r), he, rfl⟩

theorem interfaces_motive (entries : List Entry) (v : VLevel) (types : List VExpr) (name : Lean.Name) :
    FiniteConstructorPlans.motive (interfaces entries v types) name =
      (FiniteConstructorPlans.motive (table (families entries)) name).liftN types.length :=
  FiniteConstructorPlans.motive_bindInterfaces ..

theorem interfaces_recursor (entries : List Entry) (v : VLevel) (types : List VExpr)
    (hn : ((families entries).map Indexed.name).Nodup) {f : Indexed} {r : Recursor}
    (he : (f, r) ∈ entries) :
    FiniteConstructorPlans.recursor (interfaces entries v types) f.name =
      recursorTerm (families entries) v types f r := by
  obtain ⟨data, hd⟩ := table_present (families entries) (List.mem_map.mpr ⟨(f, r), he, rfl⟩)
  rw [interfaces, FiniteConstructorPlans.recursor_bindInterfaces hd]
  exact (FiniteConstructorPlans.projections (recursorTable_lookup entries v types hn he)).2

/-- Finite lookup supplies a typed recursor, using only its installed generated header. -/
theorem interfaces_recursor_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (types : List VExpr)
    (hn : ((families entries).map Indexed.name).Nodup) {f : Indexed} {r : Recursor}
    (he : (f, r) ∈ entries)
    (hr : env.HasType U Γ (r.term f) (header (families entries) v f types)) :
    env.HasType U (context Γ (prefixDomains (families entries) v types))
      (FiniteConstructorPlans.recursor (interfaces entries v types) f.name)
      (recursorType (DependentTelescope.lift ((families entries).length + types.length) 0 f.indices)
        (f.signature ((families entries).length + types.length)).expr
        (FiniteConstructorPlans.motive (interfaces entries v types) f.name)) := by
  rw [interfaces_recursor entries v types hn he, interfaces_motive]
  exact recursorTerm_typed henv (families entries) v types f r hr

end MutualEquations

end VibeMath.Research
