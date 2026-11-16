import Research.RuleComputability

/-!
Flat certificates for the core judgment. Each step's premises occur later in
the list. Flattening the already complete proof-tree language proves that this
format loses no derivations. The environment remains an explicit parameter.
-/

open Lean4Lean

namespace VibeMath.Research.TraceCertificates

open CoreSteps CoreCertificates

/-- Represent `Step` as `Nat × List VExpr × Rule`, using the field layout `(s.universes, s.context,
s.rule)`. The inverse reconstructs the original value. -/
def stepEquivalence : Step ≃ Nat × List VExpr × Rule where
  toFun s := (s.universes, s.context, s.rule)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Step := Primcodable.ofEquiv _ stepEquivalence

theorem step_data_primrec : Primrec stepEquivalence := Primrec.of_equiv

theorem conclusion_primrec : Primrec Step.conclusion :=
  RuleComputability.conclusion_primrec.comp
    ((Primrec.fst.comp step_data_primrec).pair (Primrec.fst.comp (Primrec.snd.comp step_data_primrec)))
    (Primrec.snd.comp (Primrec.snd.comp step_data_primrec))

theorem premises_primrec : Primrec Step.premises :=
  RuleComputability.premises_primrec.comp
    ((Primrec.fst.comp step_data_primrec).pair (Primrec.fst.comp (Primrec.snd.comp step_data_primrec)))
    (Primrec.snd.comp (Primrec.snd.comp step_data_primrec))

theorem conditions_primrec : PrimrecRel (fun (objects : List VObject) (s : Step) =>
    s.Conditions (FiniteCertificates.environment objects)) :=
  RuleComputability.conditions_primrec.comp
    (Primrec.fst.pair
      ((Primrec.fst.comp (step_data_primrec.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp (step_data_primrec.comp Primrec.snd)))))
    (Primrec.snd.comp (Primrec.snd.comp (step_data_primrec.comp Primrec.snd)))

/-- A trace is valid when each step satisfies its side conditions and all its premises occur as
conclusions strictly later in the list. -/
def Valid (env : VEnv) : List Step → Prop
  | [] => True
  | s :: ss => s.Conditions env ∧
      (∀ j ∈ s.premises, j ∈ ss.map Step.conclusion) ∧ Valid env ss

theorem sound {env : VEnv} {ss : List Step} (h : Valid env ss) :
    ∀ j ∈ ss.map Step.conclusion, j.Holds env := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact s.sound h.1 (fun j hp => ih h.2.2 j (h.2.1 j hp))
    · exact ih h.2.2 j hj

theorem append_valid {env : VEnv} {xs ys : List Step}
    (hx : Valid env xs) (hy : Valid env ys) : Valid env (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons s ss ih =>
    refine ⟨hx.1, ?_, ih hx.2.2⟩
    intro j hj
    change j ∈ (ss ++ ys).map Step.conclusion
    rw [List.map_append]
    exact List.mem_append_left _ (hx.2.1 j hj)

/-- List the tree root before the flattened children, so every premise occurs after the step that
uses it. -/
def flatten : Tree → List Step
  | .leaf s => [s]
  | .one s t => s :: flatten t
  | .two s t u => s :: (flatten t ++ flatten u)
  | .three s t u v => s :: (flatten t ++ flatten u ++ flatten v)

theorem flatten_conclusion (t : Tree) : t.conclusion ∈ (flatten t).map Step.conclusion := by
  cases t <;> simp [flatten, Tree.conclusion]

theorem flatten_valid {env : VEnv} {t : Tree} (h : t.Valid env) : Valid env (flatten t) := by
  induction t with
  | leaf s =>
    refine ⟨h.1, ?_, trivial⟩
    intro j hj; rw [h.2] at hj; cases hj
  | one s t ih =>
    refine ⟨h.1, ?_, ih h.2.2⟩
    intro j hj
    rw [h.2.1] at hj
    have := List.mem_singleton.mp hj
    subst j
    exact flatten_conclusion t
  | two s t u iht ihu =>
    refine ⟨h.1, ?_, append_valid (iht h.2.2.1) (ihu h.2.2.2)⟩
    intro j hj
    rw [h.2.1] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;>
      simp [List.map_append, flatten_conclusion]
  | three s t u v iht ihu ihv =>
    refine ⟨h.1, ?_, append_valid
      (append_valid (iht h.2.2.1) (ihu h.2.2.2.1)) (ihv h.2.2.2.2)⟩
    intro j hj
    rw [h.2.1] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [List.map_append, flatten_conclusion]

theorem certificate_iff (env : VEnv) (j : Judgment) :
    (∃ ss, Valid env ss ∧ j ∈ ss.map Step.conclusion) ↔ j.Holds env := by
  constructor
  · rintro ⟨ss, hs, hj⟩; exact sound hs j hj
  · intro hj
    obtain ⟨t, ht, rfl⟩ := (CoreCertificates.certified_iff env j).mpr hj
    exact ⟨flatten t, flatten_valid ht, flatten_conclusion t⟩

end VibeMath.Research.TraceCertificates
