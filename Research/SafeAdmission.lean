import Research.DeclarationPolicy
import Research.QuotientAdmission
import Research.WrapperAdmission
import Research.UnaryInductiveAdmission
import Research.PolynomialAdmission
import Research.NormalizedInductiveAdmission
import Research.ConvertedInductiveAdmission

/-!
Safe declaration admission in the formal core. Definitions and
opaque declarations must have checked bodies in the previous environment;
only the three exact standard classical axioms are permitted. Quotient admission
uses the completed core specification. The exact nonrecursive wrapper, recursive unary, and arbitrary finite polynomial schemas
have proved generators. The normalized rule additionally covers complete parsed
mutual indexed blocks with certified source permissions and ordinary index typings.
The converted rule checks complete displayed representations while retaining the
original source headers. Native normalization coverage and nested translation remain open.
-/

open Lean4Lean

namespace VibeMath.Research.SafeAdmission

/-- The completed rules, including normalized and checked converted inductive blocks. -/
inductive Step : VEnv → VDecl → VEnv → Prop where
  | admitAxiom {env env' : VEnv} {ci : VConstVal} :
    DeclarationPolicy.AllowedAxiom ci → ci.toVConstant.WF env →
    env.addConst ci.name ci.toVConstant = some env' → Step env (.axiom ci) env'
  | definition {env env' : VEnv} {ci : VDefVal} :
    ci.toVConstant.WF env → env.HasType ci.uvars [] ci.value ci.type →
    env.addConst ci.name ci.toVConstant = some env' →
    Step env (.def ci) (env'.addDefEq ci.toDefEq)
  | admitOpaque {env env' : VEnv} {ci : VDefVal} :
    ci.toVConstant.WF env → env.HasType ci.uvars [] ci.value ci.type →
    env.addConst ci.name ci.toVConstant = some env' → Step env (.opaque ci) env'
  | checkExample {env : VEnv} {ci : VDefVal} :
    ci.toVConstant.WF env → env.HasType ci.uvars [] ci.value ci.type →
    Step env (.example ci) env
  | quotient {env env' : VEnv} :
    env.QuotReady → env.addQuot = some env' → Step env .quot env'
  | wrapper {env env' : VEnv} {n : WrapperAdmission.Names} :
    WrapperAdmission.add env n = some env' →
    Step env (.induct (WrapperAdmission.declaration n)) env'

  | unary {env env' : VEnv} {n : UnaryInductiveAdmission.Names} :
    UnaryInductiveAdmission.add env n = some env' →
    Step env (.induct (UnaryInductiveAdmission.declaration n)) env'

  | polynomial {env env' : VEnv} {s : PolynomialAdmission.Schema} :
    PolynomialAdmission.add env s.typeName s.constructors = some env' →
    Step env (.induct (PolynomialConstructors.declaration s.typeName s.constructors)) env'

  | normalized {env env' : VEnv} {d : VInductDecl} :
    NormalizedInductiveAdmission.Step env d env' → Step env (.induct d) env'
  /-- Original source headers with a checked complete displayed representation. -/
  | converted {env env' : VEnv} {d : VInductDecl} :
    ConvertedInductiveAdmission.Step env d env' → Step env (.induct d) env'

theorem Step.allowed {env env' : VEnv} {d : VDecl} (h : Step env d env') :
    DeclarationPolicy.Allowed d := by
  cases h with
  | admitAxiom ha _ _ => exact ha
  | definition | admitOpaque | checkExample | quotient | wrapper | unary | polynomial | normalized | converted => trivial

theorem Step.monotone {env env' : VEnv} {d : VDecl} (h : Step env d env') : env ≤ env' := by
  cases h with
  | admitAxiom _ _ h => exact VEnv.addConst_le h
  | definition _ _ h => exact VEnv.LE.trans (VEnv.addConst_le h) VEnv.addDefEq_le
  | admitOpaque _ _ h => exact VEnv.addConst_le h
  | checkExample => exact .rfl
  | quotient _ h => exact QuotientAdmission.monotone h
  | wrapper h => exact WrapperAdmission.monotone h
  | unary h => exact UnaryInductiveAdmission.monotone h
  | polynomial h => exact PolynomialAdmission.monotone h
  | normalized h => exact h.monotone
  | converted h => exact h.monotone

theorem Step.ordered {env env' : VEnv} {d : VDecl} (h : Step env d env')
    (ordered : env.Ordered) : env'.Ordered := by
  cases h with
  | admitAxiom _ ht added => exact .const ordered ht added
  | @definition middle ci ht hv added =>
    have ordered' : middle.Ordered := .const ordered ht added
    refine .defeq ordered' ⟨?_, hv.mono (VEnv.addConst_le added)⟩
    simp only [VDefVal.toDefEq]
    rw [← (hv.levelWF ⟨⟩).2.2.instL_id]
    exact .const (VEnv.addConst_self added) VLevel.id_WF (by simp)
  | admitOpaque ht _ added => exact .const ordered ht added
  | checkExample => exact ordered
  | quotient ready added => exact QuotientAdmission.ordered ordered ready added
  | wrapper added => exact WrapperAdmission.ordered _ ordered added
  | unary added => exact UnaryInductiveAdmission.ordered _ ordered added
  | polynomial added => exact PolynomialAdmission.ordered ordered _ _ added
  | normalized h => exact h.ordered ordered
  | converted h => exact h.ordered ordered

/-- Histories are chronological: the head declaration is checked first. -/
inductive History : VEnv → List VDecl → VEnv → Prop where
  | nil {env : VEnv} : History env [] env
  | cons {env middle final : VEnv} {d : VDecl} {ds : List VDecl} :
    Step env d middle → History middle ds final → History env (d :: ds) final

theorem History.monotone {env env' : VEnv} {ds : List VDecl} (h : History env ds env') :
    env ≤ env' := by
  induction h with
  | nil => exact .rfl
  | cons step _ ih => exact VEnv.LE.trans step.monotone ih

theorem History.ordered {env env' : VEnv} {ds : List VDecl} (h : History env ds env')
    (ordered : env.Ordered) : env'.Ordered := by
  induction h with
  | nil => exact ordered
  | cons step _ ih => exact ih (step.ordered ordered)

theorem History.allowed {env env' : VEnv} {ds : List VDecl} (h : History env ds env') :
    ∀ d ∈ ds, DeclarationPolicy.Allowed d := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact step.allowed
    · exact ih d hd

end VibeMath.Research.SafeAdmission
