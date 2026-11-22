import Research.GeneratedPackage
import Lean4Lean.Theory.VDecl

/-!
Constructor generation for parameterized polynomial inductive families.
A field is either an element of the type parameter or a direct recursive value.
The number of constructors and the number/order of their fields are arbitrary.
The generator proves all constructor headers typed and all sequential insertions
ordered. It also commutes with lifting and substitution for use in recursor
construction. Recursors and computation equations are not supplied here, and
these headers alone do not add a general inductive rule to SafeAdmission.
-/

open Lean4Lean
namespace VibeMath.Research.PolynomialConstructors

/-- Field descriptions permit only parameter values or direct positive recursion. -/
inductive Field where
  /-- An element of the family's type parameter. -/
  | parameter
  /-- A value of the same family at that parameter. -/
  | recursive
  deriving DecidableEq

/-- Apply the family at an arbitrary element universe and type. -/
def carrier (name : Lean.Name) (u : VLevel) (A : VExpr) : VExpr :=
  .app (.const name [u]) A

/-- The single parameter and the resulting family share a Type universe. -/
def typeHeader : VConstant :=
  ⟨1, .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))⟩

/-- Interpret a field description in a context containing the element type. -/
def fieldType (name : Lean.Name) (u : VLevel) (A : VExpr) : Field → VExpr
  | .parameter => A
  | .recursive => carrier name u A

/-- Bind the fields in order and return the family; lift the element type
when passing each binder to avoid variable capture. -/
def telescope (name : Lean.Name) (u : VLevel) : List Field → VExpr → VExpr
  | [], A => carrier name u A
  | f :: fs, A => .forallE (fieldType name u A f) (telescope name u fs A.lift)

variable {env : VEnv} {U : Nat} {Γ : List VExpr} {name : Lean.Name} {u : VLevel} {A : VExpr}

theorem carrier_typed (hc : env.constants name = some typeHeader) (hu : u.WF U)
    (ha : env.HasType U Γ A (.sort (.succ u))) :
    env.HasType U Γ (carrier name u A) (.sort (.succ u)) := by
  have ht : env.HasType U Γ (.const name [u])
      (.forallE (.sort (.succ u)) (.sort (.succ u))) :=
    VEnv.HasType.const hc (by simpa using hu) rfl
  exact VEnv.HasType.app ht ha

theorem field_typed (hc : env.constants name = some typeHeader) (hu : u.WF U)
    (ha : env.HasType U Γ A (.sort (.succ u))) (f : Field) :
    env.HasType U Γ (fieldType name u A f) (.sort (.succ u)) := by
  cases f with
  | parameter => exact ha
  | recursive => exact carrier_typed hc hu ha

/-- Every finite field sequence produces a well-typed constructor telescope. -/
theorem telescope_typed (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (hu : u.WF U) (ha : env.HasType U Γ A (.sort (.succ u))) (fs : List Field) :
    env.IsType U Γ (telescope name u fs A) := by
  induction fs generalizing Γ A with
  | nil => exact ⟨_, carrier_typed hc hu ha⟩
  | cons f fs ih =>
    have ha' : env.HasType U (fieldType name u A f :: Γ) A.lift (.sort (.succ u)) :=
      ha.weakN henv .one
    obtain ⟨v, hv⟩ := ih ha'
    exact ⟨_, VEnv.HasType.forallE (field_typed hc hu ha f) hv⟩

/-- Bind the type parameter before the generated field telescope. -/
def constructorHeader (name : Lean.Name) (fs : List Field) : VConstant :=
  ⟨1, .forallE (.sort (.succ (.param 0))) (telescope name (.param 0) fs (.bvar 0))⟩

theorem typeHeader_wf : typeHeader.WF env := by
  exact ⟨_, VEnv.HasType.forallE (.sort (by decide)) (.sort (by decide))⟩

/-- Constructor header typing holds for arbitrary arity and recursive-field positions. -/
theorem constructor_wf (henv : env.Ordered) (hc : env.constants name = some typeHeader)
    (fs : List Field) : (constructorHeader name fs).WF env := by
  have ha : env.HasType 1 [.sort (.succ (.param 0))] (.bvar 0)
      (.sort (.succ (.param 0))) := .bvar .zero
  obtain ⟨v, hv⟩ := telescope_typed henv hc (by decide) ha fs
  exact ⟨_, VEnv.HasType.forallE (.sort (of_decide_eq_true rfl)) hv⟩

theorem field_lift (name : Lean.Name) (u : VLevel) (A : VExpr) (f : Field) (n k : Nat) :
    (fieldType name u A f).liftN n k = fieldType name u (A.liftN n k) f := by
  cases f <;> rfl

theorem telescope_lift (name : Lean.Name) (u : VLevel) (fs : List Field) (A : VExpr) (n k : Nat) :
    (telescope name u fs A).liftN n k = telescope name u fs (A.liftN n k) := by
  induction fs generalizing A k with
  | nil => rfl
  | cons f fs ih =>
    simp only [telescope, VExpr.liftN, field_lift, ih, ← VExpr.lift_liftN']

theorem field_inst (name : Lean.Name) (u : VLevel) (A a : VExpr) (f : Field) (k : Nat) :
    (fieldType name u A f).inst a k = fieldType name u (A.inst a k) f := by
  cases f <;> rfl

theorem telescope_inst (name : Lean.Name) (u : VLevel) (fs : List Field) (A a : VExpr) (k : Nat) :
    (telescope name u fs A).inst a k = telescope name u fs (A.inst a k) := by
  induction fs generalizing A k with
  | nil => rfl
  | cons f fs ih =>
    simp only [telescope, VExpr.inst, field_inst, ih, ← VExpr.lift_instN_lo]

theorem field_levels (name : Lean.Name) (u : VLevel) (A : VExpr) (f : Field)
    (ls : List VLevel) :
    (fieldType name u A f).instL ls = fieldType name (u.inst ls) (A.instL ls) f := by
  cases f <;> rfl

theorem telescope_levels (name : Lean.Name) (u : VLevel) (fs : List Field)
    (A : VExpr) (ls : List VLevel) :
    (telescope name u fs A).instL ls = telescope name (u.inst ls) fs (A.instL ls) := by
  induction fs generalizing A with
  | nil => rfl
  | cons f fs ih =>
    simp only [telescope, VExpr.instL, field_levels, ih, VExpr.lift, VExpr.instL_liftN]

/-- Instantiate a generated constructor's type parameter at any well-typed element type. -/
theorem constructor_app_typed {ctor : Lean.Name} (fs : List Field)
    (hc : env.constants ctor = some (constructorHeader name fs)) (hu : u.WF U)
    (ha : env.HasType U Γ A (.sort (.succ u))) :
    env.HasType U Γ (.app (.const ctor [u]) A) (telescope name u fs A) := by
  have ht := VEnv.HasType.const hc (ls := [u]) (Γ := Γ) (by simpa using hu) rfl
  have htype : (constructorHeader name fs).type.instL [u] =
      .forallE (.sort (.succ u)) (telescope name u fs (.bvar 0)) := by
    simp only [constructorHeader, VExpr.instL, telescope_levels]
    rfl
  rw [htype] at ht
  have applied := VEnv.HasType.app ht ha
  simpa [telescope_inst, VExpr.inst, VExpr.instVar] using applied

/-- A constructor name paired with its ordered field descriptions. -/
structure Constructor where
  /-- The global constructor name, subject to the insertion freshness check. -/
  name : Lean.Name
  /-- Each field is an element or a direct recursive value. -/
  fields : List Field
  deriving DecidableEq

/-- Generate each constructor header in declaration order. -/
def constructorHeaders (name : Lean.Name) (cs : List Constructor) :
    List (Lean.Name × VConstant) :=
  cs.map fun c => (c.name, constructorHeader name c.fields)

/-- All type and constructor headers, before any recursor or equation generation. -/
def headers (name : Lean.Name) (cs : List Constructor) : List (Lean.Name × VConstant) :=
  (name, typeHeader) :: constructorHeaders name cs

/-- The native-style input declaration represented by these polynomial field descriptions. -/
def declaration (name : Lean.Name) (cs : List Constructor) : VInductDecl :=
  { uvars := 1, nparams := 1, types := [
    { name := name, uvars := 1, type := typeHeader.type,
      ctors := cs.map fun c =>
        { name := c.name, uvars := 1, type := (constructorHeader name c.fields).type } }] }

/-- Successful insertion of arbitrarily many generated constructors has a typing
proof at every step, using only the already installed family header. -/
theorem constructor_headers_typed {env env' : VEnv} (henv : env.Ordered)
    (hc : env.constants name = some typeHeader) (cs : List Constructor)
    (h : GeneratedPackage.addHeaders env (constructorHeaders name cs) = some env') :
    GeneratedPackage.TypedHeaders env (constructorHeaders name cs) env' := by
  induction cs generalizing env with
  | nil => cases h; exact .nil
  | cons c cs ih =>
    obtain ⟨middle, added, remaining⟩ := Option.bind_eq_some_iff.mp h
    have typed := constructor_wf henv hc c.fields
    exact .cons typed added (ih (.const henv typed added)
      ((VEnv.addConst_le added).constants hc) remaining)

/-- The family and all constructors are checked in chronological order.
This is a header-phase theorem, not admission of an unchecked recursor. -/
theorem headers_typed {env env' : VEnv} (henv : env.Ordered) (name : Lean.Name)
    (cs : List Constructor) (h : GeneratedPackage.addHeaders env (headers name cs) = some env') :
    GeneratedPackage.TypedHeaders env (headers name cs) env' := by
  obtain ⟨middle, added, remaining⟩ := Option.bind_eq_some_iff.mp h
  exact .cons typeHeader_wf added
    (constructor_headers_typed (.const henv typeHeader_wf added)
      (VEnv.addConst_self added) cs remaining)

/-- Installing the generated header phase preserves environment ordering. -/
theorem headers_ordered {env env' : VEnv} (henv : env.Ordered) (name : Lean.Name)
    (cs : List Constructor) (h : GeneratedPackage.addHeaders env (headers name cs) = some env') :
    env'.Ordered := (headers_typed henv name cs h).ordered henv

end VibeMath.Research.PolynomialConstructors
