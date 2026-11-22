import Research.PolynomialHeaderComputability

/-! Primitive-recursive parsing and complete-declaration recognition for polynomial families. -/

open Lean4Lean

namespace VibeMath.Research.PolynomialComputability

open PolynomialConstructors PolynomialAdmission PolynomialCoding DeclarationCoding

/-- Accept the telescope result only when it is exactly the expected family application. -/
def parseResult (s : Lean.Name × Nat) (e : VExpr) : Option (List Field) :=
  if e = carrier s.1 (.param 0) (.bvar s.2) then some [] else none

theorem parseResult_primrec : Primrec₂ parseResult := by
  unfold parseResult
  apply Primrec.ite (Primrec.eq.comp Primrec.snd (by primrec)) (Primrec.const _) (Primrec.const _)

/-- Combine a parsed body with an exactly recognized parameter or recursive domain. -/
def parseBinder (s : Lean.Name × Nat) (domain : VExpr) (rest : Option (List Field)) :
    Option (List Field) := do
  let field ← if domain = .bvar s.2 then some Field.parameter
    else if domain = carrier s.1 (.param 0) (.bvar s.2) then some Field.recursive else none
  let tail ← rest
  return field :: tail

theorem parseBinder_primrec : Primrec (fun p : (Lean.Name × Nat) × VExpr × Option (List Field) =>
    parseBinder p.1 p.2.1 p.2.2) := by
  unfold parseBinder
  dsimp only
  apply Primrec.ite (Primrec.eq.comp (by primrec) (by primrec))
  · apply Primrec.option_bind (Primrec.const (some Field.parameter))
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  · apply Primrec.ite (Primrec.eq.comp (by primrec) (by primrec))
    · apply Primrec.option_bind (Primrec.const (some Field.recursive))
      apply Primrec.option_bind (by primrec)
      exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    · exact Primrec.const none

/-- Fold a syntax tree while retaining each original subexpression next to its parse result. -/
theorem parseFields_primrec : Primrec₂ (fun (s : Lean.Name × Nat) e => parseFields s.1 e s.2) := by
  let leaf (s : Lean.Name × Nat) (e : VExpr) := (e, parseResult s e)
  have hl : Primrec₂ leaf := Primrec.snd.pair parseResult_primrec
  let binder (s : Lean.Name × Nat) (p : (VExpr × Option (List Field)) ×
      (VExpr × Option (List Field))) :=
    (VExpr.forallE p.1.1 p.2.1, parseBinder s p.1.1 p.2.2)
  have hb : Primrec₂ binder :=
    (show Primrec (fun p : (Lean.Name × Nat) × (VExpr × Option (List Field)) ×
      (VExpr × Option (List Field)) => VExpr.forallE p.2.1.1 p.2.2.1) by primrec).pair
      (parseBinder_primrec.comp (Primrec.fst.pair
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have h := ExprCoding.fold_primrec (default : VExpr × Option (List Field))
    (fun s : Lean.Name × Nat => (s.1, s.2 + 1))
    (fun s i => leaf s (.bvar i)) (fun s u => leaf s (.sort u))
    (fun s p => leaf s (.const p.1 p.2))
    (fun s p => leaf s (.app p.1.1 p.2.1)) (fun s p => leaf s (.lam p.1.1 p.2.1)) binder
    (by primrec) (hl.comp₂ Primrec₂.left (by primrec)) (hl.comp₂ Primrec₂.left (by primrec))
    (hl.comp₂ Primrec₂.left (by primrec)) (hl.comp₂ Primrec₂.left (by primrec))
    (hl.comp₂ Primrec₂.left (by primrec)) hb
  have he (s : Lean.Name × Nat) (e : VExpr) :
      ExprCoding.fold (fun s : Lean.Name × Nat => (s.1, s.2 + 1))
        (fun s i => leaf s (.bvar i)) (fun s u => leaf s (.sort u))
        (fun s p => leaf s (.const p.1 p.2))
        (fun s p => leaf s (.app p.1.1 p.2.1)) (fun s p => leaf s (.lam p.1.1 p.2.1)) binder s e =
        (e, parseFields s.1 e s.2) := by
    induction e generalizing s <;> simp only [ExprCoding.fold, *] <;> rfl
  exact (Primrec.snd.comp₂ h).of_eq (fun s e => congrArg Prod.snd (he s e))

theorem parseConstructor_primrec : Primrec₂ parseConstructor := by
  have hb := ExprCoding.cases_primrec
    (fun _ : Unit => fun _ : Nat => (none : Option VExpr))
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ p => some p.2) (by primrec) (by primrec) (by primrec) (by primrec)
    (by primrec) (by primrec)
  have htype : Primrec (fun p : Lean.Name × VConstVal => p.2.type) :=
    RecordCoding.constant_type_primrec.comp
      ((Primrec.snd.comp const_data_primrec).comp Primrec.snd)
  have branch : Primrec₂ (fun (p : Lean.Name × VConstVal) (body : VExpr) =>
      (parseFields p.1 body 0).map (fun fs => (⟨p.2.name, fs⟩ : Constructor))) := by
    apply Primrec.option_map
      (parseFields_primrec.comp
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)) Primrec.snd)
    exact (constructor_mk
      (const_name_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd).to₂
  have h := Primrec.option_bind (hb.comp (Primrec.const ()) htype) branch
  apply h.to₂.of_eq
  intro name c
  unfold parseConstructor
  cases c.type <;> simp [Option.map_eq_bind]

theorem parseConstructors_primrec : Primrec₂ parseConstructors := by
  have hj : Primrec (fun p : Lean.Name × VConstVal × Option (List Constructor) =>
      do
        let c ← parseConstructor p.1 p.2.1
        let cs ← p.2.2
        return c :: cs) := by
    apply Primrec.option_bind (parseConstructor_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.run_primrec (fun n : Lean.Name => fun _ : VConstVal => n)
    (fun _ => some ([] : List Constructor))
    (fun n c rest => do
      let head ← parseConstructor n c
      let tail ← rest
      return head :: tail) (by primrec) (Primrec.const _) hj
  apply (h.comp Primrec.snd Primrec.fst).to₂.of_eq
  intro name cs
  induction cs <;> simp only [ListStateRecursion.run, parseConstructors, *]

/-- Whole-declaration comparison and all candidate parsing are primitive recursive. -/
theorem recognize_primrec : Primrec recognize := by
  have ht : Primrec (fun d : VInductDecl => d.types.head?) :=
    Primrec.list_head?.comp (Primrec.snd.comp (Primrec.snd.comp induct_data_primrec))
  have hn : Primrec (fun t : VInductiveType => t.name) :=
    const_name_primrec.comp (Primrec.fst.comp inductive_data_primrec)
  have hc : Primrec (fun t : VInductiveType => t.ctors) := Primrec.snd.comp inductive_data_primrec
  unfold recognize
  apply Primrec.option_bind ht
  apply Primrec.option_bind (parseConstructors_primrec.comp (hn.comp Primrec.snd) (hc.comp Primrec.snd))
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
      (declaration_primrec.comp (hn.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    (Primrec.option_some.comp (schema_mk (hn.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    (Primrec.const none)

end VibeMath.Research.PolynomialComputability
