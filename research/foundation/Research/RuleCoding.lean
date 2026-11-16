import Research.RecordCoding

/-! An effective sum-of-products representation of all thirteen core rules. -/

open Lean4Lean

namespace VibeMath.Research.RuleCoding

open CoreSteps RecordCoding

abbrev Data0 := Nat × VExpr
abbrev Data1 := VLevel × VLevel
abbrev Data2 := Lean.Name × VConstant × (List VLevel) × (List VLevel)
abbrev Data3 := VExpr × VExpr × VExpr
abbrev Data4 := VExpr × VExpr × VExpr × VExpr
abbrev Data5 := VExpr × VExpr × VExpr × VExpr × VExpr × VExpr
abbrev Data6 := VExpr × VExpr × VExpr × VExpr × VExpr × VLevel
abbrev Data7 := VExpr × VExpr × VExpr × VExpr × VLevel × VLevel
abbrev Data8 := VExpr × VExpr × VExpr × VExpr × VLevel
abbrev Data9 := VExpr × VExpr × VExpr × VExpr
abbrev Data10 := VExpr × VExpr × VExpr
abbrev Data11 := VExpr × VExpr × VExpr
abbrev Data12 := VDefEq × (List VLevel)

abbrev Data := Data0 ⊕ Data1 ⊕ Data2 ⊕ Data3 ⊕ Data4 ⊕ Data5 ⊕ Data6 ⊕ Data7 ⊕ Data8 ⊕ Data9 ⊕ Data10 ⊕ Data11 ⊕ Data12

def toData : Rule → Data
  | .bvar i ty => Sum.inl ((i, ty))
  | .sort u v => Sum.inr (Sum.inl ((u, v)))
  | .constant name ci us vs => Sum.inr (Sum.inr (Sum.inl ((name, ci, us, vs))))
  | .symmetry a b ty => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((a, b, ty)))))
  | .transitivity a b c ty => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((a, b, c, ty))))))
  | .application f fp a ap domain body => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((f, fp, a, ap, domain, body)))))))
  | .lambda domain domainp body bodyp ty u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((domain, domainp, body, bodyp, ty, u))))))))
  | .forallType domain domainp body bodyp u v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((domain, domainp, body, bodyp, u, v)))))))))
  | .conversion old new a b u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((old, new, a, b, u))))))))))
  | .beta domain body bodyType argument => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((domain, body, bodyType, argument)))))))))))
  | .eta f domain body => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((f, domain, body))))))))))))
  | .proofIrrelevance prop left right => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((prop, left, right)))))))))))))
  | .equation df us => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((df, us)))))))))))))

def ofData : Data → Rule
  | Sum.inl ((i, ty)) => .bvar i ty
  | Sum.inr (Sum.inl ((u, v))) => .sort u v
  | Sum.inr (Sum.inr (Sum.inl ((name, ci, us, vs)))) => .constant name ci us vs
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((a, b, ty))))) => .symmetry a b ty
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((a, b, c, ty)))))) => .transitivity a b c ty
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((f, fp, a, ap, domain, body))))))) => .application f fp a ap domain body
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((domain, domainp, body, bodyp, ty, u)))))))) => .lambda domain domainp body bodyp ty u
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((domain, domainp, body, bodyp, u, v))))))))) => .forallType domain domainp body bodyp u v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((old, new, a, b, u)))))))))) => .conversion old new a b u
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((domain, body, bodyType, argument))))))))))) => .beta domain body bodyType argument
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((f, domain, body)))))))))))) => .eta f domain body
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((prop, left, right))))))))))))) => .proofIrrelevance prop left right
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((df, us))))))))))))) => .equation df us

def equivalence : Rule ≃ Data where
  toFun := toData
  invFun := ofData
  left_inv r := by cases r <;> rfl
  right_inv d := by
    rcases d with d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11 | d12 <;> rfl

instance : Primcodable Rule := Primcodable.ofEquiv _ equivalence

theorem toData_primrec : Primrec toData := Primrec.of_equiv
theorem ofData_primrec : Primrec ofData := Primrec.of_equiv_symm

theorem cases_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f0 : α → Data0 → σ)
    (f1 : α → Data1 → σ)
    (f2 : α → Data2 → σ)
    (f3 : α → Data3 → σ)
    (f4 : α → Data4 → σ)
    (f5 : α → Data5 → σ)
    (f6 : α → Data6 → σ)
    (f7 : α → Data7 → σ)
    (f8 : α → Data8 → σ)
    (f9 : α → Data9 → σ)
    (f10 : α → Data10 → σ)
    (f11 : α → Data11 → σ)
    (f12 : α → Data12 → σ)
    (h0 : Primrec₂ f0)
    (h1 : Primrec₂ f1)
    (h2 : Primrec₂ f2)
    (h3 : Primrec₂ f3)
    (h4 : Primrec₂ f4)
    (h5 : Primrec₂ f5)
    (h6 : Primrec₂ f6)
    (h7 : Primrec₂ f7)
    (h8 : Primrec₂ f8)
    (h9 : Primrec₂ f9)
    (h10 : Primrec₂ f10)
    (h11 : Primrec₂ f11)
    (h12 : Primrec₂ f12)
    : Primrec₂ (fun ctx (r : Rule) => match r with
      | .bvar i ty => f0 ctx (i, ty)
      | .sort u v => f1 ctx (u, v)
      | .constant name ci us vs => f2 ctx (name, ci, us, vs)
      | .symmetry a b ty => f3 ctx (a, b, ty)
      | .transitivity a b c ty => f4 ctx (a, b, c, ty)
      | .application f fp a ap domain body => f5 ctx (f, fp, a, ap, domain, body)
      | .lambda domain domainp body bodyp ty u => f6 ctx (domain, domainp, body, bodyp, ty, u)
      | .forallType domain domainp body bodyp u v => f7 ctx (domain, domainp, body, bodyp, u, v)
      | .conversion old new a b u => f8 ctx (old, new, a, b, u)
      | .beta domain body bodyType argument => f9 ctx (domain, body, bodyType, argument)
      | .eta f domain body => f10 ctx (f, domain, body)
      | .proofIrrelevance prop left right => f11 ctx (prop, left, right)
      | .equation df us => f12 ctx (df, us)) := by
  have h : Primrec₂ (fun ctx (d : Data) => (fun d => d.elim (f0 ctx) ((fun d => d.elim (f1 ctx) ((fun d => d.elim (f2 ctx) ((fun d => d.elim (f3 ctx) ((fun d => d.elim (f4 ctx) ((fun d => d.elim (f5 ctx) ((fun d => d.elim (f6 ctx) ((fun d => d.elim (f7 ctx) ((fun d => d.elim (f8 ctx) ((fun d => d.elim (f9 ctx) ((fun d => d.elim (f10 ctx) ((fun d => d.elim (f11 ctx) (f12 ctx)))))))))))))))))))))))) d) :=
    sum_cases_primrec h0 (sum_cases_primrec h1 (sum_cases_primrec h2 (sum_cases_primrec h3 (sum_cases_primrec h4 (sum_cases_primrec h5 (sum_cases_primrec h6 (sum_cases_primrec h7 (sum_cases_primrec h8 (sum_cases_primrec h9 (sum_cases_primrec h10 (sum_cases_primrec h11 (h12))))))))))))
  apply (h.comp Primrec.fst (toData_primrec.comp Primrec.snd)).of_eq
  rintro ⟨a, r⟩
  cases r <;> rfl


theorem apply_primrec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α → Rule → σ)
    (h0 : Primrec₂ (fun x (d : Data0) => f x (Rule.bvar d.1 d.2)))
    (h1 : Primrec₂ (fun x (d : Data1) => f x (Rule.sort d.1 d.2)))
    (h2 : Primrec₂ (fun x (d : Data2) => f x (Rule.constant d.1 d.2.1 d.2.2.1 d.2.2.2)))
    (h3 : Primrec₂ (fun x (d : Data3) => f x (Rule.symmetry d.1 d.2.1 d.2.2)))
    (h4 : Primrec₂ (fun x (d : Data4) => f x (Rule.transitivity d.1 d.2.1 d.2.2.1 d.2.2.2)))
    (h5 : Primrec₂ (fun x (d : Data5) => f x (Rule.application d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2)))
    (h6 : Primrec₂ (fun x (d : Data6) => f x (Rule.lambda d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2)))
    (h7 : Primrec₂ (fun x (d : Data7) => f x (Rule.forallType d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2)))
    (h8 : Primrec₂ (fun x (d : Data8) => f x (Rule.conversion d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)))
    (h9 : Primrec₂ (fun x (d : Data9) => f x (Rule.beta d.1 d.2.1 d.2.2.1 d.2.2.2)))
    (h10 : Primrec₂ (fun x (d : Data10) => f x (Rule.eta d.1 d.2.1 d.2.2)))
    (h11 : Primrec₂ (fun x (d : Data11) => f x (Rule.proofIrrelevance d.1 d.2.1 d.2.2)))
    (h12 : Primrec₂ (fun x (d : Data12) => f x (Rule.equation d.1 d.2)))
    : Primrec₂ f := by
  have h := cases_primrec
    (fun x (d : Data0) => f x (Rule.bvar d.1 d.2))
    (fun x (d : Data1) => f x (Rule.sort d.1 d.2))
    (fun x (d : Data2) => f x (Rule.constant d.1 d.2.1 d.2.2.1 d.2.2.2))
    (fun x (d : Data3) => f x (Rule.symmetry d.1 d.2.1 d.2.2))
    (fun x (d : Data4) => f x (Rule.transitivity d.1 d.2.1 d.2.2.1 d.2.2.2))
    (fun x (d : Data5) => f x (Rule.application d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2))
    (fun x (d : Data6) => f x (Rule.lambda d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2))
    (fun x (d : Data7) => f x (Rule.forallType d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2))
    (fun x (d : Data8) => f x (Rule.conversion d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2))
    (fun x (d : Data9) => f x (Rule.beta d.1 d.2.1 d.2.2.1 d.2.2.2))
    (fun x (d : Data10) => f x (Rule.eta d.1 d.2.1 d.2.2))
    (fun x (d : Data11) => f x (Rule.proofIrrelevance d.1 d.2.1 d.2.2))
    (fun x (d : Data12) => f x (Rule.equation d.1 d.2))
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  apply h.of_eq
  intro x r
  cases r <;> rfl

end VibeMath.Research.RuleCoding
