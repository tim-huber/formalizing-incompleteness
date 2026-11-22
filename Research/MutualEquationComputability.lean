import Research.MutualEquationGeneration

/-! Primitive recursiveness of the complete finite indexed mutual equation generator. -/

open Lean4Lean

namespace VibeMath.Research.MutualEquationComputability

open MutualEquations MutualHeaders MutualHeaderCoding MutualHeaderComputability
open DependentComputability DependentCoding

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem families_rule {es : α → List Entry} (he : Primrec es) :
    Primrec (fun x => families (es x)) :=
  Primrec.list_map he (Primrec.fst.comp Primrec.snd).to₂

@[primrec] theorem prefix_rule {fs : α → List Indexed} {v : α → VLevel} {ts : α → List VExpr}
    (hf : Primrec fs) (hv : Primrec v) (ht : Primrec ts) :
    Primrec (fun x => prefixDomains (fs x) (v x) (ts x)) :=
  Primrec.list_append.comp (motiveDomains_rule hf hv)
    (MinorTelescopes.domains_primrec.comp ht (Primrec.const 0))

@[primrec] theorem recursorTerm_rule {fs : α → List Indexed} {v : α → VLevel}
    {ts : α → List VExpr} {f : α → Indexed} {r : α → Recursor}
    (hf : Primrec fs) (hv : Primrec v) (ht : Primrec ts) (hi : Primrec f) (hr : Primrec r) :
    Primrec (fun x => recursorTerm (fs x) (v x) (ts x) (f x) (r x)) :=
  applyFresh_rule (prefix_rule hf hv ht)
    (apply_rule (ComputabilityRules.const (Primrec.fst.comp hr) (Primrec.snd.comp hr))
      (indexed_parameters hi))

@[primrec] theorem recursorTable_rule {es : α → List Entry} {v : α → VLevel} {ts : α → List VExpr}
    (he : Primrec es) (hv : Primrec v) (ht : Primrec ts) :
    Primrec (fun x => recursorTable (es x) (v x) (ts x)) :=
  Primrec.list_map he
    ((indexed_name (Primrec.fst.comp Primrec.snd)).pair
      ((Primrec.const (VExpr.sort .zero)).pair
        (recursorTerm_rule (families_rule (he.comp Primrec.fst)) (hv.comp Primrec.fst)
          (ht.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂

@[primrec] theorem interfaces_rule {es : α → List Entry} {v : α → VLevel} {ts : α → List VExpr}
    (he : Primrec es) (hv : Primrec v) (ht : Primrec ts) :
    Primrec (fun x => interfaces (es x) (v x) (ts x)) :=
  FiniteConstructorPlans.bindInterfaces_primrec.comp
    ((table_rule (families_rule he)).pair ((Primrec.list_length.comp ht).pair (recursorTable_rule he hv ht)))

theorem parsed_rule {es : α → List Entry} {v : α → VLevel} {ts : α → List VExpr}
    {c : α → MutualHeaders.Constructor} {f : α → Indexed}
    (he : Primrec es) (hv : Primrec v) (ht : Primrec ts) (hc : Primrec c) (hf : Primrec f) :
    Primrec (fun x => FiniteConstructorPlans.generate (interfaces (es x) (v x) (ts x))
      ((families (es x)).map Indexed.name)
      ((families (es x)).map fun g => g.signature ((families (es x)).length + (ts x).length))
      ((f x).signature ((families (es x)).length + (ts x).length))
      ((c x).type.liftN ((families (es x)).length + (ts x).length))) := by
  have hs := families_rule he
  have hd := Primrec.nat_add.comp (Primrec.list_length.comp hs) (Primrec.list_length.comp ht)
  exact FiniteConstructorPlans.generate_primrec.comp
    ((interfaces_rule he hv ht).pair
      ((Primrec.list_map hs (indexed_name Primrec.snd).to₂).pair
        ((Primrec.list_map hs (signature_rule Primrec.snd (hd.comp Primrec.fst)).to₂).pair
          ((signature_rule hf hd).pair (liftN_rule (constructor_type hc) hd (Primrec.const 0))))))

end Rules

theorem equation_primrec : Primrec (fun p : List Entry × VLevel × List VExpr × MutualHeaders.Constructor × Nat =>
    equation p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold equation plan
  dsimp only
  apply Primrec.option_bind (Primrec.list_getElem?.comp (families_rule Primrec.fst)
    (constructor_familyIndex (by primrec)))
  apply Primrec.option_bind (parsed_rule (by primrec) (by primrec) (by primrec) (by primrec) Primrec.snd)
  apply Primrec.option_some.comp
  exact equation_rule Primrec.snd
    (FiniteConstructorPlans.motive_primrec.comp (interfaces_rule (by primrec) (by primrec) (by primrec))
      (indexed_name (by primrec)))
    (term_rule (by primrec) (by primrec) (by primrec))
    (ComputabilityRules.bvar (by primrec))
    (FiniteConstructorPlans.recursor_primrec.comp (interfaces_rule (by primrec) (by primrec) (by primrec))
      (indexed_name (by primrec)))

theorem bodies_primrec : Primrec (fun p : List Entry × VLevel × List VExpr × List MutualHeaders.Constructor =>
    bodies p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hj : Primrec (fun p : (List Entry × VLevel × List VExpr) × MutualHeaders.Constructor ×
      List MutualHeaders.Constructor × Option (List GeneratedEquations.Body) => do
      let body ← equation p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1.length
      let rest ← p.2.2.2
      pure (body :: rest)) := by
    have hargs : Primrec (fun p : (List Entry × VLevel × List VExpr) × MutualHeaders.Constructor ×
        List MutualHeaders.Constructor × Option (List GeneratedEquations.Body) =>
        (p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1.length)) := by primrec
    apply Primrec.option_bind (equation_primrec.comp hargs)
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.runWithTail_primrec
    (fun (state : List Entry × VLevel × List VExpr) (_ : MutualHeaders.Constructor) => state)
    (fun _ => some ([] : List GeneratedEquations.Body))
    (fun state c rest result => do
      let body ← equation state.1 state.2.1 state.2.2 c rest.length
      let bs ← result
      pure (body :: bs)) (by primrec) (Primrec.const _) hj
  apply (h.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).of_eq
  intro p
  rcases p with ⟨es, v, types, cs⟩
  induction cs <;> simp only [ListStateRecursion.runWithTail, bodies, *]

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem close_rule {U : α → Nat} {ds : α → List VExpr} {b : α → GeneratedEquations.Body}
    (hU : Primrec U) (hd : Primrec ds) (hb : Primrec b) :
    Primrec (fun x => close (U x) (ds x) (b x)) := by unfold close; primrec

end Rules

/-- All equations and their generated binder prefixes are computed primitive recursively. -/
theorem generate_primrec : Primrec (fun p : List Entry × VLevel × List MutualHeaders.Constructor × List VExpr × Nat =>
    MutualEquations.generate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold MutualEquations.generate
  apply Primrec.option_bind (MutualHeaderComputability.minors_primrec.comp
    (families_rule Primrec.fst) (by primrec))
  have hargs : Primrec (fun p :
      (List Entry × VLevel × List MutualHeaders.Constructor × List VExpr × Nat) × List VExpr =>
      (p.1.1, p.1.2.1, p.2, p.1.2.2.1)) := by primrec
  apply Primrec.option_bind (bodies_primrec.comp hargs)
  apply Primrec.option_some.comp
  have hbase : Primrec (fun p :
      (((List Entry × VLevel × List MutualHeaders.Constructor × List VExpr × Nat) × List VExpr) ×
        List GeneratedEquations.Body) × GeneratedEquations.Body => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.list_map Primrec.snd
    (close_rule (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbase))))
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbase))))
        (prefix_rule (families_rule (Primrec.fst.comp hbase)) (Primrec.fst.comp (Primrec.snd.comp hbase))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      Primrec.snd).to₂

end VibeMath.Research.MutualEquationComputability
