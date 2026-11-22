import Research.DependentConstructorPlans
import Research.PolynomialCoding

/-! Lossless effective encodings of general dependent constructor descriptors.
The existing equation-body encoding is reused; these encodings impose no
restriction on the lengths of parameter, index, field, or recursive-call lists.
-/

open Lean4Lean

namespace VibeMath.Research.DependentCoding

open RecursiveArguments RecursiveFieldParser RecursiveFieldSelection DependentMinors

/-- Lossless tuple representation of `Argument`. -/
def argumentEquivalence : Argument ≃ List VExpr × List VExpr where
  toFun p := (p.domains, p.indices)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableArgument : Primcodable Argument :=
  Primcodable.ofEquiv _ argumentEquivalence

theorem argument_domains_primrec : Primrec Argument.domains := Primrec.fst.comp (Primrec.of_equiv)
theorem argument_indices_primrec : Primrec Argument.indices := Primrec.snd.comp (Primrec.of_equiv)

/-- Lossless tuple representation of `Spine`. -/
def spineEquivalence : Spine ≃ Lean.Name × List VLevel × List VExpr where
  toFun p := (p.name, (p.levels, p.arguments))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSpine : Primcodable Spine :=
  Primcodable.ofEquiv _ spineEquivalence

theorem spine_name_primrec : Primrec Spine.name := Primrec.fst.comp (Primrec.of_equiv)
theorem spine_levels_primrec : Primrec Spine.levels := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv))
theorem spine_arguments_primrec : Primrec Spine.arguments := Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))

/-- Lossless tuple representation of `View`. -/
def viewEquivalence : View ≃ List VExpr × Spine where
  toFun p := (p.domains, p.target)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableView : Primcodable View :=
  Primcodable.ofEquiv _ viewEquivalence

theorem view_domains_primrec : Primrec View.domains := Primrec.fst.comp (Primrec.of_equiv)
theorem view_target_primrec : Primrec View.target := Primrec.snd.comp (Primrec.of_equiv)

/-- Lossless tuple representation of `Family`. -/
def familyEquivalence : Family ≃ Lean.Name × List VLevel × List VExpr × Nat where
  toFun p := (p.name, (p.levels, (p.parameters, p.numIndices)))
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFamily : Primcodable Family :=
  Primcodable.ofEquiv _ familyEquivalence

theorem family_name_primrec : Primrec Family.name := Primrec.fst.comp (Primrec.of_equiv)
theorem family_levels_primrec : Primrec Family.levels := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv))
theorem family_parameters_primrec : Primrec Family.parameters := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv)))
theorem family_numIndices_primrec : Primrec Family.numIndices := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv)))

/-- Lossless tuple representation of `Selected`. -/
def selectedEquivalence : Selected ≃ Family × Argument where
  toFun p := (p.family, p.argument)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSelected : Primcodable Selected :=
  Primcodable.ofEquiv _ selectedEquivalence

theorem selected_family_primrec : Primrec Selected.family := Primrec.fst.comp (Primrec.of_equiv)
theorem selected_argument_primrec : Primrec Selected.argument := Primrec.snd.comp (Primrec.of_equiv)

/-- Lossless tuple representation of `Call`. -/
def callEquivalence : Call ≃ Argument × VExpr × VExpr × VExpr × VExpr where
  toFun p := (p.argument, (p.family, (p.motive, (p.recursor, p.field))))
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableCall : Primcodable Call :=
  Primcodable.ofEquiv _ callEquivalence

theorem call_argument_primrec : Primrec Call.argument := Primrec.fst.comp (Primrec.of_equiv)
theorem call_family_primrec : Primrec Call.family := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv))
theorem call_motive_primrec : Primrec Call.motive := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv)))
theorem call_recursor_primrec : Primrec Call.recursor := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))))
theorem call_field_primrec : Primrec Call.field := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))))

/-- Lossless tuple representation of `Plan`. -/
def planEquivalence : Plan ≃ List VExpr × List VExpr × List Call where
  toFun p := (p.domains, (p.resultIndices, p.calls))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodablePlan : Primcodable Plan :=
  Primcodable.ofEquiv _ planEquivalence

theorem plan_domains_primrec : Primrec Plan.domains := Primrec.fst.comp (Primrec.of_equiv)
theorem plan_resultIndices_primrec : Primrec Plan.resultIndices := Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv))
theorem plan_calls_primrec : Primrec Plan.calls := Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv))

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem argument_domains {f : α → Argument} (hf : Primrec f) :
    Primrec (fun x => (f x).domains) := argument_domains_primrec.comp hf
@[primrec] theorem argument_indices {f : α → Argument} (hf : Primrec f) :
    Primrec (fun x => (f x).indices) := argument_indices_primrec.comp hf

@[primrec] theorem argument_mk {f0 : α → List VExpr} {f1 : α → List VExpr}
    (hf0 : Primrec f0) (hf1 : Primrec f1) :
    Primrec (fun x => Argument.mk (f0 x) (f1 x)) :=
  (Primrec.of_equiv_symm (e := argumentEquivalence)).comp (hf0.pair (hf1))

@[primrec] theorem spine_name {f : α → Spine} (hf : Primrec f) :
    Primrec (fun x => (f x).name) := spine_name_primrec.comp hf
@[primrec] theorem spine_levels {f : α → Spine} (hf : Primrec f) :
    Primrec (fun x => (f x).levels) := spine_levels_primrec.comp hf
@[primrec] theorem spine_arguments {f : α → Spine} (hf : Primrec f) :
    Primrec (fun x => (f x).arguments) := spine_arguments_primrec.comp hf

@[primrec] theorem spine_mk {f0 : α → Lean.Name} {f1 : α → List VLevel} {f2 : α → List VExpr}
    (hf0 : Primrec f0) (hf1 : Primrec f1) (hf2 : Primrec f2) :
    Primrec (fun x => Spine.mk (f0 x) (f1 x) (f2 x)) :=
  (Primrec.of_equiv_symm (e := spineEquivalence)).comp (hf0.pair (hf1.pair (hf2)))

@[primrec] theorem view_domains {f : α → View} (hf : Primrec f) :
    Primrec (fun x => (f x).domains) := view_domains_primrec.comp hf
@[primrec] theorem view_target {f : α → View} (hf : Primrec f) :
    Primrec (fun x => (f x).target) := view_target_primrec.comp hf

@[primrec] theorem view_mk {f0 : α → List VExpr} {f1 : α → Spine}
    (hf0 : Primrec f0) (hf1 : Primrec f1) :
    Primrec (fun x => View.mk (f0 x) (f1 x)) :=
  (Primrec.of_equiv_symm (e := viewEquivalence)).comp (hf0.pair (hf1))

@[primrec] theorem family_name {f : α → Family} (hf : Primrec f) :
    Primrec (fun x => (f x).name) := family_name_primrec.comp hf
@[primrec] theorem family_levels {f : α → Family} (hf : Primrec f) :
    Primrec (fun x => (f x).levels) := family_levels_primrec.comp hf
@[primrec] theorem family_parameters {f : α → Family} (hf : Primrec f) :
    Primrec (fun x => (f x).parameters) := family_parameters_primrec.comp hf
@[primrec] theorem family_numIndices {f : α → Family} (hf : Primrec f) :
    Primrec (fun x => (f x).numIndices) := family_numIndices_primrec.comp hf

@[primrec] theorem family_mk {f0 : α → Lean.Name} {f1 : α → List VLevel} {f2 : α → List VExpr} {f3 : α → Nat}
    (hf0 : Primrec f0) (hf1 : Primrec f1) (hf2 : Primrec f2) (hf3 : Primrec f3) :
    Primrec (fun x => Family.mk (f0 x) (f1 x) (f2 x) (f3 x)) :=
  (Primrec.of_equiv_symm (e := familyEquivalence)).comp (hf0.pair (hf1.pair (hf2.pair (hf3))))

@[primrec] theorem selected_family {f : α → Selected} (hf : Primrec f) :
    Primrec (fun x => (f x).family) := selected_family_primrec.comp hf
@[primrec] theorem selected_argument {f : α → Selected} (hf : Primrec f) :
    Primrec (fun x => (f x).argument) := selected_argument_primrec.comp hf

@[primrec] theorem selected_mk {f0 : α → Family} {f1 : α → Argument}
    (hf0 : Primrec f0) (hf1 : Primrec f1) :
    Primrec (fun x => Selected.mk (f0 x) (f1 x)) :=
  (Primrec.of_equiv_symm (e := selectedEquivalence)).comp (hf0.pair (hf1))

@[primrec] theorem call_argument {f : α → Call} (hf : Primrec f) :
    Primrec (fun x => (f x).argument) := call_argument_primrec.comp hf
@[primrec] theorem call_family {f : α → Call} (hf : Primrec f) :
    Primrec (fun x => (f x).family) := call_family_primrec.comp hf
@[primrec] theorem call_motive {f : α → Call} (hf : Primrec f) :
    Primrec (fun x => (f x).motive) := call_motive_primrec.comp hf
@[primrec] theorem call_recursor {f : α → Call} (hf : Primrec f) :
    Primrec (fun x => (f x).recursor) := call_recursor_primrec.comp hf
@[primrec] theorem call_field {f : α → Call} (hf : Primrec f) :
    Primrec (fun x => (f x).field) := call_field_primrec.comp hf

@[primrec] theorem call_mk {f0 : α → Argument} {f1 : α → VExpr} {f2 : α → VExpr} {f3 : α → VExpr} {f4 : α → VExpr}
    (hf0 : Primrec f0) (hf1 : Primrec f1) (hf2 : Primrec f2) (hf3 : Primrec f3) (hf4 : Primrec f4) :
    Primrec (fun x => Call.mk (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) :=
  (Primrec.of_equiv_symm (e := callEquivalence)).comp (hf0.pair (hf1.pair (hf2.pair (hf3.pair (hf4)))))

@[primrec] theorem plan_domains {f : α → Plan} (hf : Primrec f) :
    Primrec (fun x => (f x).domains) := plan_domains_primrec.comp hf
@[primrec] theorem plan_resultIndices {f : α → Plan} (hf : Primrec f) :
    Primrec (fun x => (f x).resultIndices) := plan_resultIndices_primrec.comp hf
@[primrec] theorem plan_calls {f : α → Plan} (hf : Primrec f) :
    Primrec (fun x => (f x).calls) := plan_calls_primrec.comp hf

@[primrec] theorem plan_mk {f0 : α → List VExpr} {f1 : α → List VExpr} {f2 : α → List Call}
    (hf0 : Primrec f0) (hf1 : Primrec f1) (hf2 : Primrec f2) :
    Primrec (fun x => Plan.mk (f0 x) (f1 x) (f2 x)) :=
  (Primrec.of_equiv_symm (e := planEquivalence)).comp (hf0.pair (hf1.pair (hf2)))

end Rules

end VibeMath.Research.DependentCoding
