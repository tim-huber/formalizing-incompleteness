import Research.PolynomialFields
import Research.GeneratedEquations

/-! Complete computation-rule generation for polynomial inductive families.
One rule is generated for each constructor in declaration order. All motives,
minor premises, and constructor fields are abstracted explicitly; each right
side uses the corresponding branch and recursive calls on its recursive fields.
-/

open Lean4Lean

namespace VibeMath.Research.PolynomialEquations

open PolynomialConstructors PolynomialRecursors GeneratedEquations

/-- After all branches are bound, generate the selected constructor's field rule. -/
def fields (name : Lean.Name) (u : VLevel) (c : Constructor) (A m branch rec : VExpr) : Body :=
  let ctor := .app (.const c.name [u]) A
  ⟨PolynomialFields.left name u c.fields A ctor rec,
    PolynomialFields.right name u c.fields A branch rec [],
    PolynomialFields.resultType name u c.fields A m ctor⟩

/-- Bind the remaining branches while retaining the already selected branch.
The recursor is applied to each newly bound branch as it becomes available. -/
def remaining (name : Lean.Name) (u : VLevel) (selected : Constructor) :
    List Constructor → VExpr → VExpr → VExpr → VExpr → Body
  | [], A, m, branch, rec => fields name u selected A m branch rec
  | c :: cs, A, m, branch, rec =>
    (remaining name u selected cs A.lift m.lift branch.lift (.app rec.lift (.bvar 0))).bind
      (minorType name u c A m)

/-- Generate one rule for the first branch, then recursively generate the later
rules under that branch binder. No invalid index or default rule is introduced. -/
def bodies (name : Lean.Name) (u : VLevel) : List Constructor → VExpr → VExpr → VExpr → List Body
  | [], _, _, _ => []
  | c :: cs, A, m, rec =>
    (remaining name u c cs A.lift m.lift (.bvar 0) (.app rec.lift (.bvar 0))).bind
        (minorType name u c A m) ::
      (bodies name u cs A.lift m.lift (.app rec.lift (.bvar 0))).map
        (Body.bind (minorType name u c A m))

/-- Recursor expression after binding its type parameter and motive. -/
def recursorStart (name : Lean.Name) : VExpr :=
  .app (.app (.const (.str name "rec") [.param 0, .param 1]) (.bvar 1)) (.bvar 0)

/-- Both universe-polymorphic computation equations and their types are fully
closed. The number of generated rules equals the number of constructors. -/
def equations (name : Lean.Name) (cs : List Constructor) : List VDefEq :=
  (bodies name (.param 1) cs (.bvar 1) (.bvar 0) (recursorStart name)).map fun body =>
    ((body.bind (motiveType name (.param 1) (.param 0) (.bvar 0))).bind
      (.sort (.succ (.param 1)))).close 2

theorem bodies_length (name : Lean.Name) (u : VLevel) (cs : List Constructor) (A m rec : VExpr) :
    (bodies name u cs A m rec).length = cs.length := by
  induction cs generalizing A m rec <;> simp [bodies, *]

/-- No constructor is dropped, including constructors with no fields. -/
theorem equations_length (name : Lean.Name) (cs : List Constructor) :
    (equations name cs).length = cs.length := by
  simp [equations, bodies_length]

variable {env : VEnv} {U : Nat} {Γ : List VExpr} {name : Lean.Name} {u v : VLevel}
  {A m branch rec : VExpr}

theorem fields_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (c : Constructor)
    (hconstructor : env.constants c.name = some (constructorHeader name c.fields))
    (ha : env.HasType U Γ A (.sort (.succ u)))
    (hb : env.HasType U Γ branch (minorType name u c A m))
    (hr : env.HasType U Γ rec (PolynomialFields.dependentType (carrier name u A) m)) :
    (fields name u c A m branch rec).Typed env U Γ :=
  ⟨PolynomialFields.left_typed henv hc hu c.fields ha
      (constructor_app_typed c.fields hconstructor hu ha) hr,
    PolynomialFields.right_typed henv hc hu c.fields ha [] (by simp) hb hr⟩

/-- The selected branch retains its type while every later branch is bound. -/
theorem remaining_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (selected : Constructor)
    (hselected : env.constants selected.name = some (constructorHeader name selected.fields))
    (cs : List Constructor)
    (hconstructors : ∀ c ∈ cs, env.constants c.name = some (constructorHeader name c.fields))
    (ha : env.HasType U Γ A (.sort (.succ u)))
    (hm : env.HasType U Γ m (motiveType name u v A))
    (hb : env.HasType U Γ branch (minorType name u selected A m))
    (hr : env.HasType U Γ rec (recursorTail name u cs A m)) :
    (remaining name u selected cs A m branch rec).Typed env U Γ := by
  induction cs generalizing Γ A m branch rec with
  | nil => exact fields_typed henv hc hu selected hselected ha hb hr
  | cons c cs ih =>
    obtain ⟨w, hw⟩ := minor_typed henv hc hu c (hconstructors c (List.mem_cons_self ..)) ha hm
    let Γ' := minorType name u c A m :: Γ
    have ha' : env.HasType U Γ' A.lift (.sort (.succ u)) := ha.weakN henv .one
    have hm' : env.HasType U Γ' m.lift (motiveType name u v A.lift) := hm.weakN henv .one
    have hb' : env.HasType U Γ' branch.lift (minorType name u selected A.lift m.lift) := by
      simpa only [VExpr.lift, minorType_lift] using hb.weakN henv (Ctx.LiftN.one (A := _))
    exact (ih (fun d hd => hconstructors d (List.mem_cons_of_mem _ hd)) ha' hm' hb'
      (BinderTyping.apply_fresh henv hr)).bind hw

/-- Every generated rule body has both typing derivations under the shared type and motive. -/
theorem bodies_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (cs : List Constructor)
    (hconstructors : ∀ c ∈ cs, env.constants c.name = some (constructorHeader name c.fields))
    (ha : env.HasType U Γ A (.sort (.succ u)))
    (hm : env.HasType U Γ m (motiveType name u v A))
    (hr : env.HasType U Γ rec (recursorTail name u cs A m)) :
    ∀ body ∈ bodies name u cs A m rec, body.Typed env U Γ := by
  induction cs generalizing Γ A m rec with
  | nil => simp [bodies]
  | cons c cs ih =>
    obtain ⟨w, hw⟩ := minor_typed henv hc hu c (hconstructors c (List.mem_cons_self ..)) ha hm
    let Γ' := minorType name u c A m :: Γ
    have ha' : env.HasType U Γ' A.lift (.sort (.succ u)) := ha.weakN henv .one
    have hm' : env.HasType U Γ' m.lift (motiveType name u v A.lift) := hm.weakN henv .one
    have hb' : env.HasType U Γ' (.bvar 0) (minorType name u c A.lift m.lift) := by
      simpa only [VExpr.lift, minorType_lift] using
        (VEnv.HasType.bvar (env := env) (U := U)
          (Lookup.zero (Γ := Γ) (ty := minorType name u c A m)))
    have hr' := BinderTyping.apply_fresh henv hr
    have rest := fun d hd => hconstructors d (List.mem_cons_of_mem _ hd)
    intro body hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (remaining_typed henv hc hu c (hconstructors c (List.mem_cons_self ..))
        cs rest ha' hm' hb' hr').bind hw
    · obtain ⟨inner, hi, rfl⟩ := List.mem_map.mp hb
      exact (ih rest ha' hm' hr' inner hi).bind hw

/-- Every complete generated computation equation is typed in the modeled theory.
Only the generated family, constructor, and recursor headers are required. -/
theorem equations_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (cs : List Constructor)
    (hconstructors : ∀ c ∈ cs, env.constants c.name = some (constructorHeader name c.fields))
    (hrecursor : env.constants (.str name "rec") = some (recursorHeader name cs)) :
    ∀ eq ∈ equations name cs, eq.WF env := by
  have hrec := VEnv.HasType.const0 hrecursor (recursor_wf henv hc cs hconstructors)
  have first := BinderTyping.apply_fresh henv hrec
  have second := BinderTyping.apply_fresh henv first
  have ha : env.HasType 2 [.sort (.succ (.param 1))] (.bvar 0)
      (.sort (.succ (.param 1))) := .bvar .zero
  obtain ⟨w, hw⟩ := motive_typed hc (by decide) (show (VLevel.param 0).WF 2 by decide) ha
  have ha' : env.HasType 2 [motiveType name (.param 1) (.param 0) (.bvar 0),
      .sort (.succ (.param 1))] (.bvar 1) (.sort (.succ (.param 1))) := .bvar (.succ .zero)
  have hm : env.HasType 2 [motiveType name (.param 1) (.param 0) (.bvar 0),
      .sort (.succ (.param 1))] (.bvar 0) (motiveType name (.param 1) (.param 0) (.bvar 1)) :=
    .bvar .zero
  have typed := bodies_typed henv hc (by decide) cs hconstructors ha' hm second
  intro eq he
  obtain ⟨body, hb, rfl⟩ := List.mem_map.mp he
  exact (((typed body hb).bind hw).bind (VEnv.HasType.sort (of_decide_eq_true rfl))).close

end VibeMath.Research.PolynomialEquations
