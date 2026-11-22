import Research.PolynomialConstructors

/-! Dependent recursor headers for arbitrary polynomial constructor descriptions.
Each recursive field contributes an induction hypothesis after all constructor
fields, matching Lean's recursor convention. The result universe is arbitrary.
This module checks types, not yet computation equations or native admission. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialRecursors

open PolynomialConstructors

/-- A universe-valued family over the inductive type. -/
def motiveType (name : Lean.Name) (u v : VLevel) (A : VExpr) : VExpr :=
  .forallE (carrier name u A) (.sort v)

/-- Bind induction hypotheses for recursive fields, then return the motive at
the complete constructor application. The hypotheses do not occur in the result. -/
def hypotheses (m target : VExpr) : List VExpr → VExpr
  | [] => .app m target
  | t :: ts => .forallE (.app m t) (hypotheses m target ts).lift

/-- Accumulate constructor arguments and recursive fields while binding every
field. Induction hypotheses are appended after all fields have been bound. -/
def minorAux (name : Lean.Name) (u : VLevel) :
    List Field → VExpr → VExpr → VExpr → List VExpr → VExpr
  | [], _, m, ctor, tails => hypotheses m ctor tails
  | f :: fs, A, m, ctor, tails =>
    .forallE (fieldType name u A f)
      (minorAux name u fs A.lift m.lift (.app ctor.lift (.bvar 0))
        (match f with
        | .parameter => tails.map VExpr.lift
        | .recursive => tails.map VExpr.lift ++ [.bvar 0]))

/-- The complete branch type for one constructor, including every recursive hypothesis. -/
def minorType (name : Lean.Name) (u : VLevel) (c : Constructor) (A m : VExpr) : VExpr :=
  minorAux name u c.fields A m (.app (.const c.name [u]) A) []

/-- Bind all branches in declaration order and then the major argument. -/
def recursorTail (name : Lean.Name) (u : VLevel) : List Constructor → VExpr → VExpr → VExpr
  | [], A, m => .forallE (carrier name u A) (.app m.lift (.bvar 0))
  | c :: cs, A, m => .forallE (minorType name u c A m)
      (recursorTail name u cs A.lift m.lift)

/-- A full recursor header, with the result-universe parameter at index zero
and the element-universe parameter at index one. -/
def recursorHeader (name : Lean.Name) (cs : List Constructor) : VConstant :=
  ⟨2, .forallE (.sort (.succ (.param 1)))
    (.forallE (motiveType name (.param 1) (.param 0) (.bvar 0))
      (recursorTail name (.param 1) cs (.bvar 1) (.bvar 0)))⟩

variable {env : VEnv} {U : Nat} {Γ : List VExpr} {name : Lean.Name}
  {u v : VLevel} {A m ctor : VExpr}

theorem motive_typed (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (hv : v.WF U) (ha : env.HasType U Γ A (.sort (.succ u))) :
    env.IsType U Γ (motiveType name u v A) :=
  ⟨_, VEnv.HasType.forallE (carrier_typed hc hu ha) (.sort hv)⟩

theorem hypotheses_typed (henv : env.Ordered) {T target : VExpr}
    (hm : env.HasType U Γ m (.forallE T (.sort v)))
    (ht : env.HasType U Γ target T) (tails : List VExpr)
    (htails : ∀ t ∈ tails, env.HasType U Γ t T) :
    env.IsType U Γ (hypotheses m target tails) := by
  induction tails with
  | nil => exact ⟨_, VEnv.HasType.app hm ht⟩
  | cons t ts ih =>
    obtain ⟨w, hw⟩ := ih (fun x hx => htails x (List.mem_cons_of_mem _ hx))
    exact ⟨_, VEnv.HasType.forallE (VEnv.HasType.app hm (htails t (List.mem_cons_self ..)))
      (hw.weakN henv .one)⟩

/-- Branch generation preserves typing for arbitrary constructor arity and any
positions of recursive fields. No caller supplies the resulting branch type. -/
theorem minor_aux_typed (henv : env.Ordered)
    (hc : env.constants name = some typeHeader) (hu : u.WF U)
    (fs : List Field) (ha : env.HasType U Γ A (.sort (.succ u)))
    (hm : env.HasType U Γ m (motiveType name u v A))
    (hctor : env.HasType U Γ ctor (telescope name u fs A)) (tails : List VExpr)
    (htails : ∀ t ∈ tails, env.HasType U Γ t (carrier name u A)) :
    env.IsType U Γ (minorAux name u fs A m ctor tails) := by
  induction fs generalizing Γ A m ctor tails with
  | nil => exact hypotheses_typed henv hm hctor tails htails
  | cons f fs ih =>
    let Γ' := fieldType name u A f :: Γ
    have ha' : env.HasType U Γ' A.lift (.sort (.succ u)) := ha.weakN henv .one
    have hm' : env.HasType U Γ' m.lift (motiveType name u v A.lift) := hm.weakN henv .one
    have shifted : env.HasType U Γ' ctor.lift (telescope name u (f :: fs) A.lift) := by
      simpa only [VExpr.lift, telescope_lift] using hctor.weakN henv (Ctx.LiftN.one (A := _))
    have arg : env.HasType U Γ' (.bvar 0) (fieldType name u A.lift f) := by
      simpa only [VExpr.lift, field_lift] using
        (VEnv.HasType.bvar (env := env) (U := U) (Lookup.zero (Γ := Γ)
          (ty := fieldType name u A f)))
    have call : env.HasType U Γ' (.app ctor.lift (.bvar 0)) (telescope name u fs A.lift) := by
      have applied := VEnv.HasType.app shifted arg
      simpa only [telescope_inst, VExpr.inst_lift] using applied
    have oldtails : ∀ t ∈ tails.map VExpr.lift,
        env.HasType U Γ' t (carrier name u A.lift) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (htails x hx).weakN henv .one
    have domain := field_typed hc hu ha f
    cases f with
    | parameter =>
      obtain ⟨w, hw⟩ := ih ha' hm' call _ oldtails
      exact ⟨_, VEnv.HasType.forallE domain hw⟩
    | recursive =>
      have all : ∀ t ∈ tails.map VExpr.lift ++ [.bvar 0],
          env.HasType U Γ' t (carrier name u A.lift) := by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact oldtails t ht
        · have he := List.mem_singleton.mp ht
          subst t
          exact arg
      obtain ⟨w, hw⟩ := ih ha' hm' call _ all
      exact ⟨_, VEnv.HasType.forallE domain hw⟩

/-- Instantiate the constructor constant and generate its checked dependent branch type. -/
theorem minor_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (c : Constructor)
    (hconstructor : env.constants c.name = some (constructorHeader name c.fields))
    (ha : env.HasType U Γ A (.sort (.succ u)))
    (hm : env.HasType U Γ m (motiveType name u v A)) :
    env.IsType U Γ (minorType name u c A m) :=
  minor_aux_typed henv hc hu c.fields ha hm (constructor_app_typed c.fields hconstructor hu ha)
    [] (by simp)

/-- Arbitrarily many generated branches can be bound before the dependent major premise. -/
theorem recursor_tail_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (cs : List Constructor)
    (hconstructors : ∀ c ∈ cs, env.constants c.name = some (constructorHeader name c.fields))
    (ha : env.HasType U Γ A (.sort (.succ u)))
    (hm : env.HasType U Γ m (motiveType name u v A)) :
    env.IsType U Γ (recursorTail name u cs A m) := by
  induction cs generalizing Γ A m with
  | nil =>
    have hm' : env.HasType U (carrier name u A :: Γ) m.lift
        (motiveType name u v A.lift) := hm.weakN henv .one
    have arg : env.HasType U (carrier name u A :: Γ) (.bvar 0)
        (carrier name u A.lift) := .bvar .zero
    exact ⟨_, VEnv.HasType.forallE (carrier_typed hc hu ha) (VEnv.HasType.app hm' arg)⟩
  | cons c cs ih =>
    obtain ⟨w, hw⟩ := minor_typed henv hc hu c (hconstructors c (List.mem_cons_self ..)) ha hm
    have ha' : env.HasType U (minorType name u c A m :: Γ) A.lift (.sort (.succ u)) :=
      ha.weakN henv .one
    have hm' : env.HasType U (minorType name u c A m :: Γ) m.lift
        (motiveType name u v A.lift) := hm.weakN henv .one
    obtain ⟨z, hz⟩ := ih (fun d hd => hconstructors d (List.mem_cons_of_mem _ hd)) ha' hm'
    exact ⟨_, VEnv.HasType.forallE hw hz⟩

/-- Every generated recursor header is well typed once its family and constructors
are present, for any finite constructor list and any finite field lists. -/
theorem recursor_wf (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (cs : List Constructor)
    (hconstructors : ∀ c ∈ cs, env.constants c.name = some (constructorHeader name c.fields)) :
    (recursorHeader name cs).WF env := by
  have ha : env.HasType 2 [.sort (.succ (.param 1))] (.bvar 0)
      (.sort (.succ (.param 1))) := .bvar .zero
  obtain ⟨w, hw⟩ := motive_typed hc (by decide) (show (VLevel.param 0).WF 2 by decide) ha
  have ha' : env.HasType 2 [motiveType name (.param 1) (.param 0) (.bvar 0),
      .sort (.succ (.param 1))] (.bvar 1) (.sort (.succ (.param 1))) := .bvar (.succ .zero)
  have hm : env.HasType 2 [motiveType name (.param 1) (.param 0) (.bvar 0),
      .sort (.succ (.param 1))] (.bvar 0) (motiveType name (.param 1) (.param 0) (.bvar 1)) :=
    .bvar .zero
  obtain ⟨z, hz⟩ := recursor_tail_typed henv hc (by decide) cs hconstructors ha' hm
  exact ⟨_, VEnv.HasType.forallE (.sort (of_decide_eq_true rfl)) (VEnv.HasType.forallE hw hz)⟩

end VibeMath.Research.PolynomialRecursors
