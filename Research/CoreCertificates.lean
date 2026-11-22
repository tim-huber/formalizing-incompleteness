import Research.CoreSteps

/-!
# Finite proof certificates for the full core judgment

Certificate validity checks each local rule and requires its premises to be
exactly the conclusions of its children. Arity is at most three, including
proof irrelevance. The certificate datatype contains only finite syntax data.
Decidability of environment-equation membership is an explicit parameter;
admissible declaration histories and Mathlib-formal computability remain work.
-/

open Lean4Lean

namespace VibeMath.Research.CoreCertificates

open CoreSteps

/-- An inference-rule instance together with its universe bound and local context; its premises and
conclusion are computed from this data. -/
structure Step where
  /-- Number of available universe parameters for this inference step. -/
  universes : Nat
  /-- Local variable types in newest-binder-first order. -/
  context : List VExpr
  /-- The rule constructor and explicit expression data determining this step. -/
  rule : Rule
  deriving DecidableEq

/-- Compute the judgment concluded by the rule in its stored context. -/
def Step.conclusion (s : Step) : Judgment := s.rule.conclusion s.universes s.context
/-- Compute the ordered list of judgments required by the rule. -/
def Step.premises (s : Step) : List Judgment := s.rule.premises s.universes s.context
/-- The rule's non-premise obligations, such as environment membership and universe well-formedness. -/
def Step.Conditions (env : VEnv) (s : Step) : Prop :=
  s.rule.Conditions env s.universes s.context

instance (env : VEnv) [DecidablePred env.defeqs] (s : Step) : Decidable (s.Conditions env) :=
  Rule.decidableConditions env s.universes s.context s.rule

theorem Step.sound {env : VEnv} (s : Step) (h : s.Conditions env)
    (premises : ∀ j ∈ s.premises, j.Holds env) : s.conclusion.Holds env :=
  s.rule.sound h premises

/-- A finite derivation candidate with at most three children per node; validity checks the required
arity and premise order. -/
inductive Tree where
  | leaf (step : Step)
  | one (step : Step) (child : Tree)
  | two (step : Step) (left right : Tree)
  | three (step : Step) (first second third : Tree)
  deriving DecidableEq

/-- The root step's conclusion, independently of whether the tree is valid. -/
def Tree.conclusion : Tree → Judgment
  | .leaf s | .one s _ | .two s _ _ | .three s _ _ _ => s.conclusion

/-- Every node satisfies its side conditions and its children prove exactly its ordered premises. -/
def Tree.Valid (env : VEnv) : Tree → Prop
  | .leaf s => s.Conditions env ∧ s.premises = []
  | .one s t => s.Conditions env ∧ s.premises = [t.conclusion] ∧ t.Valid env
  | .two s t u =>
    s.Conditions env ∧ s.premises = [t.conclusion, u.conclusion] ∧ t.Valid env ∧ u.Valid env
  | .three s t u v =>
    s.Conditions env ∧ s.premises = [t.conclusion, u.conclusion, v.conclusion] ∧
      t.Valid env ∧ u.Valid env ∧ v.Valid env

instance Tree.decidableValid (env : VEnv) [DecidablePred env.defeqs] :
    (t : Tree) → Decidable (t.Valid env)
  | .leaf _ => by unfold Tree.Valid; infer_instance
  | .one _ t => by
    haveI := t.decidableValid env
    unfold Tree.Valid
    infer_instance
  | .two _ t u => by
    haveI := t.decidableValid env
    haveI := u.decidableValid env
    unfold Tree.Valid
    infer_instance
  | .three _ t u v => by
    haveI := t.decidableValid env
    haveI := u.decidableValid env
    haveI := v.decidableValid env
    unfold Tree.Valid
    infer_instance

theorem Tree.sound {env : VEnv} (t : Tree) (h : t.Valid env) : t.conclusion.Holds env := by
  induction t with
  | leaf s =>
    apply s.sound h.1
    intro j hj
    rw [h.2] at hj
    cases hj
  | one s t ih =>
    apply s.sound h.1
    intro j hj
    rw [h.2.1] at hj
    have : j = t.conclusion := List.mem_singleton.mp hj
    subst j
    exact ih h.2.2
  | two s t u iht ihu =>
    apply s.sound h.1
    intro j hj
    rw [h.2.1] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact iht h.2.2.1
    have : j = u.conclusion := List.mem_singleton.mp hj
    subst j
    exact ihu h.2.2.2
  | three s t u v iht ihu ihv =>
    apply s.sound h.1
    intro j hj
    rw [h.2.1] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact iht h.2.2.1
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ihu h.2.2.2.1
    have : j = v.conclusion := List.mem_singleton.mp hj
    subst j
    exact ihv h.2.2.2.2

/-- A judgment is the conclusion of some finite valid derivation tree. -/
def Certified (env : VEnv) (j : Judgment) : Prop :=
  ∃ t : Tree, t.Valid env ∧ t.conclusion = j

private theorem leaf_certificate {env : VEnv} (s : Step)
    (h : s.Conditions env) (hp : s.premises = []) : Certified env s.conclusion :=
  ⟨.leaf s, ⟨h, hp⟩, rfl⟩

private theorem one_certificate {env : VEnv} (s : Step) {a : Judgment}
    (h : s.Conditions env) (hp : s.premises = [a])
    (ha : Certified env a) : Certified env s.conclusion := by
  obtain ⟨t, ht, he⟩ := ha
  exact ⟨.one s t, ⟨h, by simpa [he] using hp, ht⟩, rfl⟩

private theorem two_certificate {env : VEnv} (s : Step) {a b : Judgment}
    (h : s.Conditions env) (hp : s.premises = [a, b])
    (ha : Certified env a) (hb : Certified env b) : Certified env s.conclusion := by
  obtain ⟨t, ht, he⟩ := ha
  obtain ⟨u, hu, he'⟩ := hb
  exact ⟨.two s t u, ⟨h, by simpa [he, he'] using hp, ht, hu⟩, rfl⟩

private theorem three_certificate {env : VEnv} (s : Step) {a b c : Judgment}
    (h : s.Conditions env) (hp : s.premises = [a, b, c])
    (ha : Certified env a) (hb : Certified env b) (hc : Certified env c) :
    Certified env s.conclusion := by
  obtain ⟨t, ht, he⟩ := ha
  obtain ⟨u, hu, he'⟩ := hb
  obtain ⟨v, hv, he''⟩ := hc
  exact ⟨.three s t u v, ⟨h, by simpa [he, he', he''] using hp, ht, hu, hv⟩, rfl⟩

theorem complete {env : VEnv} {U : Nat} {Γ : List VExpr} {a b ty : VExpr}
    (h : env.IsDefEq U Γ a b ty) : Certified env ⟨U, Γ, a, b, ty⟩ := by
  induction h with
  | @bvar Γ i A h =>
    exact leaf_certificate ⟨U, Γ, .bvar i A⟩ (lookup_iff.mpr h) rfl
  | @sortDF u v Γ hu hv he =>
    exact leaf_certificate ⟨U, Γ, .sort u v⟩ ⟨hu, hv, he⟩ rfl
  | @constDF name ci us vs Γ hc hu hv hl he =>
    exact leaf_certificate ⟨U, Γ, .constant name ci us vs⟩ ⟨hc, hu, hv, hl, he⟩ rfl
  | @symm Γ a b ty _ ih =>
    exact one_certificate ⟨U, Γ, .symmetry a b ty⟩ trivial rfl ih
  | @trans Γ a b ty c _ _ ih₁ ih₂ =>
    exact two_certificate ⟨U, Γ, .transitivity a b c ty⟩ trivial rfl ih₁ ih₂
  | @appDF Γ f f' A B a a' _ _ ih₁ ih₂ =>
    exact two_certificate ⟨U, Γ, .application f f' a a' A B⟩ trivial rfl ih₁ ih₂
  | @lamDF Γ A A' u b b' ty _ _ ih₁ ih₂ =>
    exact two_certificate ⟨U, Γ, .lambda A A' b b' ty u⟩ trivial rfl ih₁ ih₂
  | @forallEDF Γ A A' u b b' v _ _ ih₁ ih₂ =>
    exact two_certificate ⟨U, Γ, .forallType A A' b b' u v⟩ trivial rfl ih₁ ih₂
  | @defeqDF Γ A B u a b _ _ ih₁ ih₂ =>
    exact two_certificate ⟨U, Γ, .conversion A B a b u⟩ trivial rfl ih₁ ih₂
  | @beta A Γ b B a _ _ ih₁ ih₂ =>
    exact two_certificate ⟨U, Γ, .beta A b B a⟩ trivial rfl ih₁ ih₂
  | @eta Γ f A B _ ih =>
    exact one_certificate ⟨U, Γ, .eta f A B⟩ trivial rfl ih
  | @proofIrrel Γ p h h' _ _ _ ih₁ ih₂ ih₃ =>
    exact three_certificate ⟨U, Γ, .proofIrrelevance p h h'⟩ trivial rfl ih₁ ih₂ ih₃
  | @extra df us Γ hd hu hl =>
    exact leaf_certificate ⟨U, Γ, .equation df us⟩ ⟨hd, hu, hl⟩ rfl

/-- Decide tree validity using decidable membership in the environment's equation relation. -/
def check (env : VEnv) [DecidablePred env.defeqs] (t : Tree) : Bool := decide (t.Valid env)

theorem check_iff (env : VEnv) [DecidablePred env.defeqs] (t : Tree) :
    check env t = true ↔ t.Valid env := by simp [check]

theorem certified_iff (env : VEnv) (j : Judgment) : Certified env j ↔ j.Holds env := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact t.sound ht
  · cases j with
    | mk U Γ a b ty => exact complete

theorem accepted_iff (env : VEnv) [DecidablePred env.defeqs] (j : Judgment) :
    (∃ t : Tree, check env t = true ∧ t.conclusion = j) ↔ j.Holds env := by
  simpa only [check_iff, Certified] using certified_iff env j

#print axioms Tree.sound
#print axioms complete
#print axioms accepted_iff

end VibeMath.Research.CoreCertificates
