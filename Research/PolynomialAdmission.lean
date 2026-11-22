import Research.PolynomialEquations
import Research.GeneratedPackageLookups

/-! Complete generated packages for arbitrary finite polynomial signatures.
The number of constructors and the number and order of their parameter or direct
recursive fields are unrestricted. Freshness, typing of all headers, and typing
of both sides of every generated equation are proved for successful installation.
This remains a single-parameter, unindexed schema; it is not all Lean inductives.
-/

open Lean4Lean

namespace VibeMath.Research.PolynomialAdmission

open PolynomialConstructors PolynomialRecursors

/-- A family name and arbitrarily many constructors with explicitly described fields. -/
structure Schema where
  /-- The name of the single family. -/
  typeName : Lean.Name
  /-- Ordered constructor names and field descriptions. -/
  constructors : List Constructor
  deriving DecidableEq

/-- The family, constructors, and dependent recursor in dependency order. -/
def headers (name : Lean.Name) (cs : List Constructor) : List (Lean.Name × VConstant) :=
  PolynomialConstructors.headers name cs ++ [(.str name "rec", recursorHeader name cs)]

/-- All generated headers followed by one complete equation per constructor. -/
def package (name : Lean.Name) (cs : List Constructor) : GeneratedPackage.Package :=
  ⟨headers name cs, PolynomialEquations.equations name cs⟩

/-- Install a finite polynomial signature, checking every generated name for freshness. -/
def add (env : VEnv) (name : Lean.Name) (cs : List Constructor) : Option VEnv :=
  GeneratedPackage.add env (package name cs)

/-- Installing the header phase verifies all dependencies before the recursor is added. -/
theorem headers_typed {env env' : VEnv} (henv : env.Ordered) (name : Lean.Name)
    (cs : List Constructor)
    (h : GeneratedPackage.addHeaders env (headers name cs) = some env') :
    GeneratedPackage.TypedHeaders env (headers name cs) env' := by
  rw [headers, GeneratedPackage.addHeaders_append] at h
  obtain ⟨middle, first, last⟩ := Option.bind_eq_some_iff.mp h
  have typed := PolynomialConstructors.headers_typed henv name cs first
  have hmiddle := typed.ordered henv
  have family := GeneratedPackage.addHeaders_lookup first (name, typeHeader) (List.mem_cons_self ..)
  have constructors : ∀ c ∈ cs,
      middle.constants c.name = some (constructorHeader name c.fields) := by
    intro c hc
    exact GeneratedPackage.addHeaders_lookup first _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  obtain ⟨final, inserted, hfinal⟩ := Option.bind_eq_some_iff.mp last
  cases hfinal
  exact typed.append (.cons (recursor_wf hmiddle family cs constructors) inserted .nil)

/-- The complete generated package preserves ordered typing, including every
computation equation. No recursor or equation typing assumption is requested. -/
theorem ordered {env env' : VEnv} (henv : env.Ordered) (name : Lean.Name)
    (cs : List Constructor) (h : add env name cs = some env') : env'.Ordered := by
  obtain ⟨middle, inserted, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmiddle := (headers_typed henv name cs inserted).ordered henv
  have family := GeneratedPackage.addHeaders_lookup inserted (name, typeHeader)
    (List.mem_append_left _ (List.mem_cons_self ..))
  have constructors : ∀ c ∈ cs,
      middle.constants c.name = some (constructorHeader name c.fields) := by
    intro c hc
    exact GeneratedPackage.addHeaders_lookup inserted _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  have recursor := GeneratedPackage.addHeaders_lookup inserted
    (.str name "rec", recursorHeader name cs) (List.mem_append_right _ (List.mem_cons_self ..))
  exact GeneratedPackage.addEquations_ordered hmiddle _
    (PolynomialEquations.equations_typed hmiddle family cs constructors recursor)

/-- Successful installation preserves every earlier constant and equation. -/
theorem monotone {env env' : VEnv} {name : Lean.Name} {cs : List Constructor}
    (h : add env name cs = some env') : env ≤ env' := GeneratedPackage.monotone h

end VibeMath.Research.PolynomialAdmission
