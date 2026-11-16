import Lean4Lean.Theory.Typing.Lemmas

/-!
# Every core proof uses finitely much of its environment

A proof records only finitely many constant lookups and definitional equations.
It can be replayed in any environment preserving those exact observations.
Consequently a proof in a directed union of environments already exists at an
indexed stage. This is a prerequisite for enumerating proofs through finite
declaration histories; it does not itself establish computability of checking.
-/

open Lean4Lean

namespace VibeMath.Research.FiniteSupport

theorem hasObjects_append (env : VEnv) (left right : List VObject) :
    env.HasObjects (left ++ right) ↔ env.HasObjects left ∧ env.HasObjects right := by
  induction left with
  | nil => simp [VEnv.HasObjects]
  | cons object rest ih => cases object <;> simp [VEnv.HasObjects, ih, and_assoc]

/-- The claim depends on finitely many observations of `env`, and holds in every environment
containing those observations. -/
def Supported (env : VEnv) (claim : VEnv → Prop) : Prop :=
  ∃ objects : List VObject, env.HasObjects objects ∧
    ∀ other, other.HasObjects objects → claim other

namespace Supported

theorem empty {env : VEnv} {claim : VEnv → Prop} (h : ∀ other, claim other) :
    Supported env claim := ⟨[], trivial, fun other _ => h other⟩

theorem map {env : VEnv} {P Q : VEnv → Prop} (h : Supported env P)
    (f : ∀ other, P other → Q other) : Supported env Q := by
  obtain ⟨objects, present, replay⟩ := h
  exact ⟨objects, present, fun other hobjects => f other (replay other hobjects)⟩

theorem map₂ {env : VEnv} {P Q R : VEnv → Prop}
    (hp : Supported env P) (hq : Supported env Q)
    (f : ∀ other, P other → Q other → R other) : Supported env R := by
  obtain ⟨ps, hps, replayP⟩ := hp
  obtain ⟨qs, hqs, replayQ⟩ := hq
  refine ⟨ps ++ qs, (hasObjects_append env ps qs).mpr ⟨hps, hqs⟩, ?_⟩
  intro other present
  obtain ⟨presentP, presentQ⟩ := (hasObjects_append other ps qs).mp present
  exact f other (replayP other presentP) (replayQ other presentQ)

theorem map₃ {env : VEnv} {P Q R S : VEnv → Prop}
    (hp : Supported env P) (hq : Supported env Q) (hr : Supported env R)
    (f : ∀ other, P other → Q other → R other → S other) : Supported env S :=
  (hp.map₂ hq (fun _ p q => And.intro p q)).map₂ hr (fun other pq r => f other pq.1 pq.2 r)

end Supported

/-- All thirteen core typing/equality rules are covered, including conversion,
beta, eta, proof irrelevance, and environment-specific definitional equations. -/
theorem equality_supported {env : VEnv} {U : Nat} {Γ : List VExpr} {a b type : VExpr}
    (h : env.IsDefEq U Γ a b type) : Supported env (fun other => other.IsDefEq U Γ a b type) := by
  induction h with
  | bvar lookup => exact .empty (fun _ => .bvar lookup)
  | sortDF h₁ h₂ h₃ => exact .empty (fun _ => .sortDF h₁ h₂ h₃)
  | constDF lookup h₁ h₂ h₃ h₄ =>
    exact ⟨[.const _ _], ⟨lookup, trivial⟩,
      fun _ present => .constDF present.1 h₁ h₂ h₃ h₄⟩
  | symm _ ih => exact ih.map (fun _ => .symm)
  | trans _ _ ih₁ ih₂ => exact ih₁.map₂ ih₂ (fun _ => .trans)
  | appDF _ _ ih₁ ih₂ => exact ih₁.map₂ ih₂ (fun _ => .appDF)
  | lamDF _ _ ih₁ ih₂ => exact ih₁.map₂ ih₂ (fun _ => .lamDF)
  | forallEDF _ _ ih₁ ih₂ => exact ih₁.map₂ ih₂ (fun _ => .forallEDF)
  | defeqDF _ _ ih₁ ih₂ => exact ih₁.map₂ ih₂ (fun _ => .defeqDF)
  | beta _ _ ih₁ ih₂ => exact ih₁.map₂ ih₂ (fun _ => .beta)
  | eta _ ih => exact ih.map (fun _ => .eta)
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact ih₁.map₃ ih₂ ih₃ (fun _ => .proofIrrel)
  | extra equation h₁ h₂ =>
    exact ⟨[.defeq _], ⟨equation, trivial⟩, fun _ present => .extra present.1 h₁ h₂⟩

theorem typing_supported {env : VEnv} {U : Nat} {Γ : List VExpr} {proof type : VExpr}
    (h : env.HasType U Γ proof type) :
    Supported env (fun other => other.HasType U Γ proof type) := equality_supported h

/-- Every constant and equation of the environment occurs at some stage; different observations may
occur at different stages. -/
structure CoveredBy (env : VEnv) (stages : Nat → VEnv) : Prop where
  constants : ∀ name ci, env.constants name = some ci →
    ∃ stage, (stages stage).constants name = some ci
  equations : ∀ equation, env.defeqs equation → ∃ stage, (stages stage).defeqs equation

/-- Every two stages embed into a common later choice of stage; the index need not exceed either
original index. -/
def Directed (stages : Nat → VEnv) : Prop :=
  ∀ i j, ∃ k, stages i ≤ stages k ∧ stages j ≤ stages k

theorem objects_in_stage {env : VEnv} {stages : Nat → VEnv}
    (cover : CoveredBy env stages) (directed : Directed stages)
    {objects : List VObject} (present : env.HasObjects objects) :
    ∃ stage, (stages stage).HasObjects objects := by
  induction objects with
  | nil => exact ⟨0, trivial⟩
  | cons object rest ih =>
    cases object with
    | const name ci =>
      obtain ⟨i, hi⟩ := cover.constants name ci present.1
      obtain ⟨j, hj⟩ := ih present.2
      obtain ⟨k, hik, hjk⟩ := directed i j
      exact ⟨k, hik.constants hi, hj.mono hjk⟩
    | defeq equation =>
      obtain ⟨i, hi⟩ := cover.equations equation present.1
      obtain ⟨j, hj⟩ := ih present.2
      obtain ⟨k, hik, hjk⟩ := directed i j
      exact ⟨k, hik.defeqs hi, hj.mono hjk⟩

/-- A proof in a possibly infinite environment appears in one indexed stage
of any directed family covering its declarations and equations. -/
theorem typing_in_stage {env : VEnv} {stages : Nat → VEnv}
    (cover : CoveredBy env stages) (directed : Directed stages)
    {U : Nat} {Γ : List VExpr} {proof type : VExpr}
    (h : env.HasType U Γ proof type) :
    ∃ stage, (stages stage).HasType U Γ proof type := by
  obtain ⟨objects, present, replay⟩ := typing_supported h
  obtain ⟨stage, hstage⟩ := objects_in_stage cover directed present
  exact ⟨stage, replay _ hstage⟩

theorem typing_iff_stage {env : VEnv} {stages : Nat → VEnv}
    (cover : CoveredBy env stages) (directed : Directed stages)
    (included : ∀ stage, stages stage ≤ env)
    {U : Nat} {Γ : List VExpr} {proof type : VExpr} :
    env.HasType U Γ proof type ↔ ∃ stage, (stages stage).HasType U Γ proof type := by
  constructor
  · exact typing_in_stage cover directed
  · rintro ⟨stage, h⟩
    exact h.mono (included stage)

#print axioms equality_supported
#print axioms typing_iff_stage

end VibeMath.Research.FiniteSupport
