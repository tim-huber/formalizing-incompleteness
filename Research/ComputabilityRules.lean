import Research.RecordCoding

/-! Composition rules for the primitive-recursion tactic, backed by checked theorems. -/

open Lean4Lean

namespace VibeMath.Research.ComputabilityRules

variable {α : Type*} [Primcodable α]

@[primrec] theorem bvar {f0 : α → Nat} (h0 : Primrec f0) :
    Primrec (fun x => (VExpr.bvar) (f0 x)) :=
  ExprCoding.bvar_primrec.comp h0

@[primrec] theorem sort {f0 : α → VLevel} (h0 : Primrec f0) :
    Primrec (fun x => (VExpr.sort) (f0 x)) :=
  ExprCoding.sort_primrec.comp h0

@[primrec] theorem const {f0 : α → Lean.Name} {f1 : α → List VLevel} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VExpr.const) (f0 x) (f1 x)) :=
  ExprCoding.const_primrec.comp h0 h1

@[primrec] theorem app {f0 : α → VExpr} {f1 : α → VExpr} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VExpr.app) (f0 x) (f1 x)) :=
  ExprCoding.app_primrec.comp h0 h1

@[primrec] theorem lam {f0 : α → VExpr} {f1 : α → VExpr} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VExpr.lam) (f0 x) (f1 x)) :=
  ExprCoding.lam_primrec.comp h0 h1

@[primrec] theorem forallE {f0 : α → VExpr} {f1 : α → VExpr} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VExpr.forallE) (f0 x) (f1 x)) :=
  ExprCoding.forallE_primrec.comp h0 h1

@[primrec] theorem level_succ {f0 : α → VLevel} (h0 : Primrec f0) :
    Primrec (fun x => (VLevel.succ) (f0 x)) :=
  LevelCoding.succ_primrec.comp h0

@[primrec] theorem level_imax {f0 : α → VLevel} {f1 : α → VLevel} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VLevel.imax) (f0 x) (f1 x)) :=
  LevelCoding.imax_primrec.comp h0 h1

@[primrec] theorem level_max {f0 : α → VLevel} {f1 : α → VLevel} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VLevel.max) (f0 x) (f1 x)) :=
  LevelCoding.max_primrec.comp h0 h1

@[primrec] theorem lift {f0 : α → VExpr} (h0 : Primrec f0) :
    Primrec (fun x => (fun e : VExpr => e.lift) (f0 x)) :=
  ExprCoding.lift_primrec.comp h0

@[primrec] theorem instL {f0 : α → List VLevel} {f1 : α → VExpr} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VExpr.instL) (f0 x) (f1 x)) :=
  ExprCoding.instL_primrec.comp h0 h1

@[primrec] theorem instantiate {f0 : α → VExpr} {f1 : α → VExpr} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (fun e a : VExpr => e.inst a) (f0 x) (f1 x)) :=
  ExprCoding.instantiate_primrec.comp h0 h1

@[primrec] theorem constant_uvars {f0 : α → VConstant} (h0 : Primrec f0) :
    Primrec (fun x => (VConstant.uvars) (f0 x)) :=
  RecordCoding.constant_uvars_primrec.comp h0

@[primrec] theorem constant_type {f0 : α → VConstant} (h0 : Primrec f0) :
    Primrec (fun x => (VConstant.type) (f0 x)) :=
  RecordCoding.constant_type_primrec.comp h0

@[primrec] theorem equation_uvars {f0 : α → VDefEq} (h0 : Primrec f0) :
    Primrec (fun x => (VDefEq.uvars) (f0 x)) :=
  RecordCoding.equation_uvars_primrec.comp h0

@[primrec] theorem equation_lhs {f0 : α → VDefEq} (h0 : Primrec f0) :
    Primrec (fun x => (VDefEq.lhs) (f0 x)) :=
  RecordCoding.equation_lhs_primrec.comp h0

@[primrec] theorem equation_rhs {f0 : α → VDefEq} (h0 : Primrec f0) :
    Primrec (fun x => (VDefEq.rhs) (f0 x)) :=
  RecordCoding.equation_rhs_primrec.comp h0

@[primrec] theorem equation_type {f0 : α → VDefEq} (h0 : Primrec f0) :
    Primrec (fun x => (VDefEq.type) (f0 x)) :=
  RecordCoding.equation_type_primrec.comp h0

@[primrec] theorem object_const {f0 : α → Lean.Name} {f1 : α → VConstant} (h0 : Primrec f0) (h1 : Primrec f1) :
    Primrec (fun x => (VObject.const) (f0 x) (f1 x)) :=
  RecordCoding.object_const_primrec.comp h0 h1

@[primrec] theorem object_defeq {f0 : α → VDefEq} (h0 : Primrec f0) :
    Primrec (fun x => (VObject.defeq) (f0 x)) :=
  RecordCoding.object_defeq_primrec.comp h0

@[primrec] theorem judgment {u : α → Nat} {ctx : α → List VExpr}
    {a b ty : α → VExpr} (hu : Primrec u) (hc : Primrec ctx)
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec ty) :
    Primrec (fun x => CoreSteps.Judgment.mk (u x) (ctx x) (a x) (b x) (ty x)) :=
  RecordCoding.judgment_mk_primrec.comp (hu.pair (hc.pair (ha.pair (hb.pair ht))))

end VibeMath.Research.ComputabilityRules
