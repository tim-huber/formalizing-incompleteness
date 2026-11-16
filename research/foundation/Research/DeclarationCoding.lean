import Research.RecordCoding
import Lean4Lean.Theory.VDecl

/-! Effective encodings of Lean4Lean's actual declaration data. -/

open Lean4Lean

namespace VibeMath.Research.DeclarationCoding

open RecordCoding

def constValEquivalence : VConstVal ≃ Lean.Name × VConstant where
  toFun ci := (ci.name, ci.toVConstant)
  invFun p := { p.2 with name := p.1 }
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable VConstVal := Primcodable.ofEquiv _ constValEquivalence

def defValEquivalence : VDefVal ≃ VConstVal × VExpr where
  toFun ci := (ci.toVConstVal, ci.value)
  invFun p := { p.1 with value := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable VDefVal := Primcodable.ofEquiv _ defValEquivalence

def inductiveTypeEquivalence : VInductiveType ≃ VConstVal × List VConstVal where
  toFun ci := (ci.toVConstVal, ci.ctors)
  invFun p := { p.1 with ctors := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable VInductiveType := Primcodable.ofEquiv _ inductiveTypeEquivalence

def inductDeclEquivalence : VInductDecl ≃ Nat × Nat × List VInductiveType where
  toFun d := (d.uvars, d.nparams, d.types)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable VInductDecl := Primcodable.ofEquiv _ inductDeclEquivalence

abbrev DeclarationData :=
  VConstVal ⊕ VDefVal ⊕ VDefVal ⊕ VDefVal ⊕ Unit ⊕ VInductDecl ⊕ List VDefVal

def toData : VDecl → DeclarationData
  | .axiom ci => .inl ci
  | .def ci => .inr (.inl ci)
  | .opaque ci => .inr (.inr (.inl ci))
  | .example ci => .inr (.inr (.inr (.inl ci)))
  | .quot => .inr (.inr (.inr (.inr (.inl ()))))
  | .induct d => .inr (.inr (.inr (.inr (.inr (.inl d)))))
  | .mutualDef ds => .inr (.inr (.inr (.inr (.inr (.inr ds)))))

def ofData : DeclarationData → VDecl
  | .inl ci => .axiom ci
  | .inr (.inl ci) => .def ci
  | .inr (.inr (.inl ci)) => .opaque ci
  | .inr (.inr (.inr (.inl ci))) => .example ci
  | .inr (.inr (.inr (.inr (.inl _)))) => .quot
  | .inr (.inr (.inr (.inr (.inr (.inl d))))) => .induct d
  | .inr (.inr (.inr (.inr (.inr (.inr ds))))) => .mutualDef ds

def declarationEquivalence : VDecl ≃ DeclarationData where
  toFun := toData
  invFun := ofData
  left_inv d := by cases d <;> rfl
  right_inv d := by
    rcases d with x | x | x | x | x | x | x <;> cases x <;> rfl

instance : Primcodable VDecl := Primcodable.ofEquiv _ declarationEquivalence

theorem const_data_primrec : Primrec constValEquivalence := Primrec.of_equiv
theorem def_data_primrec : Primrec defValEquivalence := Primrec.of_equiv
theorem inductive_data_primrec : Primrec inductiveTypeEquivalence := Primrec.of_equiv
theorem induct_data_primrec : Primrec inductDeclEquivalence := Primrec.of_equiv
theorem declaration_data_primrec : Primrec toData := Primrec.of_equiv

theorem const_name_primrec : Primrec VConstVal.name := Primrec.fst.comp const_data_primrec
theorem const_constant_primrec : Primrec VConstVal.toVConstant := Primrec.snd.comp const_data_primrec
theorem def_const_primrec : Primrec VDefVal.toVConstVal := Primrec.fst.comp def_data_primrec
theorem def_value_primrec : Primrec VDefVal.value := Primrec.snd.comp def_data_primrec

theorem cases_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    (ax : α → VConstVal → σ) (df op ex : α → VDefVal → σ) (qu : α → Unit → σ)
    (ind : α → VInductDecl → σ) (blockFn : α → List VDefVal → σ)
    (hax : Primrec₂ ax) (hdf : Primrec₂ df) (hop : Primrec₂ op) (hex : Primrec₂ ex)
    (hqu : Primrec₂ qu) (hind : Primrec₂ ind) (hmut : Primrec₂ blockFn) :
    Primrec₂ (fun (a : α) (d : VDecl) => match d with
      | .axiom ci => ax a ci
      | .def ci => df a ci
      | .opaque ci => op a ci
      | .example ci => ex a ci
      | .quot => qu a ()
      | .induct d => ind a d
      | .mutualDef ds => blockFn a ds) := by
  have hs := sum_cases_primrec hax
    (sum_cases_primrec hdf
      (sum_cases_primrec hop
        (sum_cases_primrec hex
          (sum_cases_primrec hqu (sum_cases_primrec hind hmut)))))
  have h := hs.comp Primrec.fst (declaration_data_primrec.comp Primrec.snd)
  apply h.of_eq
  rintro ⟨a, d⟩
  cases d <;> rfl

theorem apply_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    (f : α → VDecl → σ)
    (hax : Primrec₂ (fun a ci => f a (.axiom ci)))
    (hdf : Primrec₂ (fun a ci => f a (.def ci)))
    (hop : Primrec₂ (fun a ci => f a (.opaque ci)))
    (hex : Primrec₂ (fun a ci => f a (.example ci)))
    (hqu : Primrec₂ (fun a (_ : Unit) => f a .quot))
    (hind : Primrec₂ (fun a d => f a (.induct d)))
    (hmut : Primrec₂ (fun a ds => f a (.mutualDef ds))) : Primrec₂ f := by
  have h := cases_primrec _ _ _ _ _ _ _ hax hdf hop hex hqu hind hmut
  apply h.of_eq
  intro a d
  cases d <;> rfl

end VibeMath.Research.DeclarationCoding
