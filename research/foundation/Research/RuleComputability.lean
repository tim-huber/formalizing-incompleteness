import Research.RuleCoding
import Research.ComputabilityRules
import Research.FiniteSideConditions

open Lean4Lean

namespace VibeMath.Research.RuleComputability

open CoreSteps

theorem conclusion_primrec :
    Primrec₂ (fun (p : Nat × List VExpr) (r : Rule) => r.conclusion p.1 p.2) := by
  apply RuleCoding.apply_primrec <;> unfold Rule.conclusion <;> primrec

theorem premises_primrec :
    Primrec₂ (fun (p : Nat × List VExpr) (r : Rule) => r.premises p.1 p.2) := by
  apply RuleCoding.apply_primrec <;> unfold Rule.premises <;> primrec

section Rules

variable {α : Type*} [Primcodable α]

@[local primrec] theorem lookup_rule {ctx : α → List VExpr} {i : α → Nat}
    (hc : Primrec ctx) (hi : Primrec i) : Primrec (fun x => lookup (ctx x) (i x)) :=
  FiniteSideConditions.lookup_primrec.comp hc hi

@[local primrec] theorem constant_rule {os : α → List VObject} {n : α → Lean.Name}
    (ho : Primrec os) (hn : Primrec n) :
    Primrec (fun x => FiniteCertificates.lookupConstant (os x) (n x)) :=
  FiniteSideConditions.lookupConstant_primrec.comp ho hn

@[local primrec] theorem wf_rule {n : α → Nat} {u : α → VLevel}
    (hn : Primrec n) (hu : Primrec u) : PrimrecPred (fun x => (u x).WF (n x)) :=
  LevelCoding.wf_primrec.comp hn hu

@[local primrec] theorem equiv_rule {u v : α → VLevel} (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred (fun x => u x ≈ v x) := LevelSmallModel.equiv_primrec.comp hu hv

@[local primrec] theorem levels_wf_rule {n : α → Nat} {ls : α → List VLevel}
    (hn : Primrec n) (hl : Primrec ls) : PrimrecPred (fun x => ∀ u ∈ ls x, u.WF (n x)) :=
  FiniteSideConditions.levels_wf_primrec.comp hn hl

@[local primrec] theorem levels_equiv_rule {us vs : α → List VLevel}
    (hu : Primrec us) (hv : Primrec vs) : PrimrecPred (fun x => List.Forall₂ (· ≈ ·) (us x) (vs x)) :=
  FiniteSideConditions.levels_equiv_primrec.comp hu hv

@[local primrec] theorem member_rule {o : α → VObject} {os : α → List VObject}
    (ho : Primrec o) (hs : Primrec os) : PrimrecPred (fun x => o x ∈ os x) :=
  FiniteSideConditions.object_mem_primrec.comp ho hs

theorem conditions_primrec : PrimrecRel (fun (p : List VObject × Nat × List VExpr) (r : Rule) =>
    r.Conditions (FiniteCertificates.environment p.1) p.2.1 p.2.2) := by
  classical
  apply Primrec₂.primrecRel
  apply RuleCoding.apply_primrec
  all_goals apply PrimrecPred.decide
  all_goals simp only [Rule.Conditions, FiniteCertificates.environment]
  all_goals primrec

end Rules

end VibeMath.Research.RuleComputability
