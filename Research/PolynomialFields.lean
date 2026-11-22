import Research.PolynomialLifting
import Research.BinderTyping

/-! Computation bodies after the type, motive, and recursor branches are bound.
Constructor fields are bound generically. The right side applies the selected
branch to the fields and to recursive calls on every recursive field. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialFields

open PolynomialConstructors PolynomialRecursors

/-- A dependent function whose result at `t` is `m t`. -/
def dependentType (T m : VExpr) : VExpr := .forallE T (.app m.lift (.bvar 0))

theorem dependentType_lift (T m : VExpr) (n k : Nat) :
    (dependentType T m).liftN n k = dependentType (T.liftN n k) (m.liftN n k) := by
  simp only [dependentType, VExpr.liftN, ← VExpr.lift_liftN', liftVar_zero]

/-- Feed the recursive result of each tail to the already field-applied branch. -/
def applyHypotheses (rec : VExpr) : VExpr → List VExpr → VExpr
  | branch, [] => branch
  | branch, t :: ts => applyHypotheses rec (.app branch (.app rec t)) ts

/-- The equation type binds constructor fields and returns the motive at their constructor. -/
def resultType (name : Lean.Name) (u : VLevel) : List Field → VExpr → VExpr → VExpr → VExpr
  | [], _, m, ctor => .app m ctor
  | f :: fs, A, m, ctor => .forallE (fieldType name u A f)
      (resultType name u fs A.lift m.lift (.app ctor.lift (.bvar 0)))

/-- The left side calls the recursor at the complete constructor application. -/
def left (name : Lean.Name) (u : VLevel) : List Field → VExpr → VExpr → VExpr → VExpr
  | [], _, ctor, rec => .app rec ctor
  | f :: fs, A, ctor, rec => .lam (fieldType name u A f)
      (left name u fs A.lift (.app ctor.lift (.bvar 0)) rec.lift)

/-- The right side binds fields in order, passes them to the branch, and appends
recursive calls for the recursive fields after all fields have been bound. -/
def right (name : Lean.Name) (u : VLevel) :
    List Field → VExpr → VExpr → VExpr → List VExpr → VExpr
  | [], _, branch, rec, tails => applyHypotheses rec branch tails
  | f :: fs, A, branch, rec, tails => .lam (fieldType name u A f)
      (right name u fs A.lift (.app branch.lift (.bvar 0)) rec.lift
        (match f with
        | .parameter => tails.map VExpr.lift
        | .recursive => tails.map VExpr.lift ++ [.bvar 0]))

variable {env : VEnv} {U : Nat} {Γ : List VExpr} {name : Lean.Name} {u : VLevel}
  {A m ctor rec branch : VExpr}

/-- A recursive call at a typed argument has the corresponding motive instance. -/
theorem dependent_apply {T t : VExpr} (hr : env.HasType U Γ rec (dependentType T m))
    (ht : env.HasType U Γ t T) : env.HasType U Γ (.app rec t) (.app m t) := by
  have applied := VEnv.HasType.app hr ht
  simpa only [VExpr.inst, VExpr.inst_lift, VExpr.instVar_zero] using applied

/-- Every recursive result fills the next induction-hypothesis binder of the branch. -/
theorem hypotheses_applied {T target : VExpr}
    (hr : env.HasType U Γ rec (dependentType T m)) (tails : List VExpr)
    (htails : ∀ t ∈ tails, env.HasType U Γ t T)
    (hb : env.HasType U Γ branch (hypotheses m target tails)) :
    env.HasType U Γ (applyHypotheses rec branch tails) (.app m target) := by
  induction tails generalizing branch with
  | nil => exact hb
  | cons t ts ih =>
    have call := dependent_apply hr (htails t (List.mem_cons_self ..))
    have applied := VEnv.HasType.app hb call
    rw [VExpr.inst_lift] at applied
    exact ih (fun x hx => htails x (List.mem_cons_of_mem _ hx)) applied

/-- The generated left side is typed for any finite constructor-field description. -/
theorem left_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (fs : List Field) (ha : env.HasType U Γ A (.sort (.succ u)))
    (hctor : env.HasType U Γ ctor (telescope name u fs A))
    (hr : env.HasType U Γ rec (dependentType (carrier name u A) m)) :
    env.HasType U Γ (left name u fs A ctor rec) (resultType name u fs A m ctor) := by
  induction fs generalizing Γ A m ctor rec with
  | nil => exact dependent_apply hr hctor
  | cons f fs ih =>
    have ha' : env.HasType U (fieldType name u A f :: Γ) A.lift (.sort (.succ u)) :=
      ha.weakN henv .one
    have hctor' := BinderTyping.apply_fresh henv hctor
    have hr' : env.HasType U (fieldType name u A f :: Γ) rec.lift
        (dependentType (carrier name u A.lift) m.lift) := by
      simpa only [VExpr.lift, dependentType_lift, carrier, VExpr.liftN] using hr.weakN henv (Ctx.LiftN.one (A := _))
    exact VEnv.HasType.lam (field_typed hc hu ha f) (ih ha' hctor' hr')

/-- The generated right side has the same type, with one genuine recursive call
for each recursive field and no caller-supplied computation proof. -/
theorem right_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (fs : List Field) (ha : env.HasType U Γ A (.sort (.succ u)))
    (tails : List VExpr) (htails : ∀ t ∈ tails, env.HasType U Γ t (carrier name u A))
    (hb : env.HasType U Γ branch (minorAux name u fs A m ctor tails))
    (hr : env.HasType U Γ rec (dependentType (carrier name u A) m)) :
    env.HasType U Γ (right name u fs A branch rec tails) (resultType name u fs A m ctor) := by
  induction fs generalizing Γ A m ctor rec branch tails with
  | nil => exact hypotheses_applied hr tails htails hb
  | cons f fs ih =>
    let Γ' := fieldType name u A f :: Γ
    have ha' : env.HasType U Γ' A.lift (.sort (.succ u)) := ha.weakN henv .one
    have hb' := BinderTyping.apply_fresh henv hb
    have hr' : env.HasType U Γ' rec.lift
        (dependentType (carrier name u A.lift) m.lift) := by
      simpa only [VExpr.lift, dependentType_lift, carrier, VExpr.liftN] using hr.weakN henv (Ctx.LiftN.one (A := _))
    have oldtails : ∀ t ∈ tails.map VExpr.lift,
        env.HasType U Γ' t (carrier name u A.lift) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (htails x hx).weakN henv .one
    have domain := field_typed hc hu ha f
    cases f with
    | parameter => exact VEnv.HasType.lam domain (ih ha' _ oldtails hb' hr')
    | recursive =>
      have all : ∀ t ∈ tails.map VExpr.lift ++ [.bvar 0],
          env.HasType U Γ' t (carrier name u A.lift) := by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact oldtails t ht
        · have he := List.mem_singleton.mp ht
          subst t
          exact .bvar .zero
      exact VEnv.HasType.lam domain (ih ha' _ all hb' hr')

end VibeMath.Research.PolynomialFields
