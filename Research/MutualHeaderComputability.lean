import Research.MutualHeaderCoding

/-! Primitive-recursive assembly of complete indexed mutual recursor headers. -/

open Lean4Lean

namespace VibeMath.Research.MutualHeaderComputability

open MutualHeaders MutualHeaderCoding DependentCoding DependentComputability

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem signature_rule {f : α → Indexed} {n : α → Nat}
    (hf : Primrec f) (hn : Primrec n) : Primrec (fun x => (f x).signature (n x)) :=
  family_mk (indexed_name hf) (indexed_levels hf)
    (Primrec.list_map (indexed_parameters hf)
      ((liftN_rule Primrec.snd (hn.comp Primrec.fst) (Primrec.const 0)).to₂))
    (Primrec.list_length.comp (indexed_indices hf))

@[primrec] theorem indexedFamily_rule {f : α → Indexed} (hf : Primrec f) :
    Primrec (fun x => (f x).family) :=
  (Primrec.of_equiv_symm (e := MutualRecursors.familyEquivalence)).comp
    ((indexed_name hf).pair ((indexed_indices hf).pair
      ((apply_rule (ComputabilityRules.const (indexed_name hf) (indexed_levels hf))
        (indexed_parameters hf)).pair (indexed_level hf))))

@[primrec] theorem term_rule {c : α → Constructor} {f : α → Indexed} {n : α → Nat}
    (hc : Primrec c) (hf : Primrec f) (hn : Primrec n) :
    Primrec (fun x => (c x).term (f x) (n x)) :=
  apply_rule (ComputabilityRules.const (constructor_name hc) (indexed_levels hf))
    (Primrec.list_map (indexed_parameters hf)
      ((liftN_rule Primrec.snd (hn.comp Primrec.fst) (Primrec.const 0)).to₂))

end Rules

theorem motiveTable_primrec : Primrec MutualRecursors.motiveTable := by
  have hj : Primrec (fun p : Unit × MutualRecursors.Family × List MutualRecursors.Family ×
      FiniteConstructorPlans.Table =>
      (p.2.1.name, VExpr.bvar p.2.2.1.length, VExpr.sort .zero) :: p.2.2.2) :=
    Primrec.list_cons.comp
      ((MutualRecursors.family_name_primrec.comp (Primrec.fst.comp Primrec.snd)).pair
        ((ComputabilityRules.bvar (by primrec)).pair (Primrec.const (VExpr.sort .zero))))
      (by primrec)
  have h := ListStateRecursion.runWithTail_primrec
    (fun (_ : Unit) (_ : MutualRecursors.Family) => ()) (fun _ => ([] : FiniteConstructorPlans.Table))
    (fun _ f rest result => (f.name, VExpr.bvar rest.length, VExpr.sort .zero) :: result)
    (Primrec.const ()) (Primrec.const []) hj
  apply (h.comp Primrec.id (Primrec.const ())).of_eq
  intro fs
  induction fs <;> simp only [id_eq] at * <;>
    simp only [ListStateRecursion.runWithTail, MutualRecursors.motiveTable, *]

theorem table_primrec : Primrec table :=
  motiveTable_primrec.comp (Primrec.list_map Primrec.id (indexedFamily_rule Primrec.snd).to₂)

theorem motiveDomains_primrec : Primrec₂ motiveDomains :=
  MutualRecursors.motives_primrec.comp
    ((Primrec.list_map Primrec.fst (indexedFamily_rule Primrec.snd).to₂).pair
      (Primrec.snd.pair (Primrec.const 0)))

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem table_rule {fs : α → List Indexed} (hf : Primrec fs) :
    Primrec (fun x => table (fs x)) := table_primrec.comp hf

@[primrec] theorem motiveDomains_rule {fs : α → List Indexed} {v : α → VLevel}
    (hf : Primrec fs) (hv : Primrec v) :
    Primrec (fun x => motiveDomains (fs x) (v x)) := motiveDomains_primrec.comp hf hv

end Rules

theorem planFor_primrec : Primrec (fun p : List Indexed × Constructor × Indexed => planFor p.1 p.2.1 p.2.2) := by
  have hs : Primrec (fun p : List Indexed × Constructor × Indexed =>
      (table p.1, p.1.map Indexed.name, p.1.map (fun f => f.signature p.1.length),
        p.2.2.signature p.1.length, p.2.1.type.liftN p.1.length)) :=
    (table_rule Primrec.fst).pair
      ((Primrec.list_map Primrec.fst (indexed_name Primrec.snd).to₂).pair
        ((Primrec.list_map Primrec.fst
          (signature_rule Primrec.snd (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).to₂).pair
          ((signature_rule (Primrec.snd.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)).pair
            (liftN_rule (constructor_type (Primrec.fst.comp Primrec.snd))
              (Primrec.list_length.comp Primrec.fst) (Primrec.const 0)))))
  exact FiniteConstructorPlans.generate_primrec.comp hs

theorem minor_primrec : Primrec₂ minor := by
  unfold minor
  apply Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst (constructor_familyIndex Primrec.snd))
  apply Primrec.option_bind (planFor_primrec.comp
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  apply Primrec.option_some.comp
  exact minorType_rule Primrec.snd
    (FiniteConstructorPlans.motive_primrec.comp (table_rule (by primrec)) (indexed_name (by primrec)))
    (term_rule (by primrec) (by primrec) (by primrec))

theorem minors_primrec : Primrec₂ minors := by
  have hj : Primrec (fun p : List Indexed × Constructor × Option (List VExpr) => do
      let A ← minor p.1 p.2.1
      let rest ← p.2.2
      pure (A :: rest)) := by
    apply Primrec.option_bind (minor_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.run_primrec
    (fun (fs : List Indexed) (_ : Constructor) => fs) (fun _ => some ([] : List VExpr))
    (fun fs c rest => do
      let A ← minor fs c
      let types ← rest
      pure (A :: types)) (by primrec) (Primrec.const _) hj
  apply (h.comp Primrec.snd Primrec.fst).to₂.of_eq
  intro fs cs
  induction cs <;> simp only [ListStateRecursion.run, minors, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem resultType_rule {fs : α → List Indexed} {f : α → Indexed}
    (hs : Primrec fs) (hf : Primrec f) : Primrec (fun x => resultType (fs x) (f x)) :=
  recursorType_rule
    (telescopeLift_rule (indexed_indices hf) (Primrec.list_length.comp hs) (Primrec.const 0))
    (familyExpr_rule (signature_rule hf (Primrec.list_length.comp hs)))
    (FiniteConstructorPlans.motive_primrec.comp (table_rule hs) (indexed_name hf))

@[primrec] theorem header_rule {fs : α → List Indexed} {v : α → VLevel}
    {f : α → Indexed} {types : α → List VExpr}
    (hs : Primrec fs) (hv : Primrec v) (hf : Primrec f) (ht : Primrec types) :
    Primrec (fun x => header (fs x) (v x) (f x) (types x)) :=
  foralls_rule (motiveDomains_rule hs hv) (hypotheses_rule ht (resultType_rule hs hf))

end Rules

/-- Complete generated recursor headers, with all motives and minors, are primitive recursive. -/
theorem generate_primrec : Primrec (fun p : List Indexed × VLevel × List Constructor × Nat =>
    generate p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold generate
  apply Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst (by primrec))
  apply Primrec.option_bind (minors_primrec.comp (by primrec) (by primrec))
  exact Primrec.option_some.comp (header_rule (by primrec) (by primrec) (by primrec) Primrec.snd)

end VibeMath.Research.MutualHeaderComputability
