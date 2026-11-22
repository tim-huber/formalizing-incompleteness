import Research.DependentCoding
import Research.DependentBinderComputability
import Research.StrictPositivityComputability

/-! Effective extraction and interface checking for normalized recursive fields. -/

open Lean4Lean

namespace VibeMath.Research.DependentComputability

open DependentCoding RecursiveFieldParser

/-- Extend a parsed spine by the next original argument expression. -/
def pushSpine (s : Option Spine) (a : VExpr) : Option Spine :=
  s.map fun s => { s with arguments := s.arguments ++ [a] }

/-- A bare family application has no function domains. -/
def spineView (s : Option Spine) : Option View := s.map fun s => ⟨[], s⟩

/-- Preserve the next dependent function domain during parsing. -/
def pushDomain (A : VExpr) (v : Option View) : Option View :=
  v.map fun v => { v with domains := A :: v.domains }

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem list_take_rule {β : Type*} [Primcodable β] {n : α → Nat} {xs : α → List β}
    (hn : Primrec n) (hx : Primrec xs) : Primrec (fun x => (xs x).take (n x)) :=
  Primrec.list_take.comp hn hx

@[primrec] theorem list_drop_rule {β : Type*} [Primcodable β] {n : α → Nat} {xs : α → List β}
    (hn : Primrec n) (hx : Primrec xs) : Primrec (fun x => (xs x).drop (n x)) :=
  Primrec.list_drop.comp hn hx

@[primrec] theorem pushSpine_rule {s : α → Option Spine} {a : α → VExpr}
    (hs : Primrec s) (ha : Primrec a) : Primrec (fun x => pushSpine (s x) (a x)) := by
  apply Primrec.option_map hs
  exact (spine_mk (spine_name Primrec.snd) (spine_levels Primrec.snd)
    (Primrec.list_append.comp (spine_arguments Primrec.snd)
      (Primrec.list_cons.comp (ha.comp Primrec.fst) (Primrec.const [])))).to₂

@[primrec] theorem spineView_rule {s : α → Option Spine} (hs : Primrec s) :
    Primrec (fun x => spineView (s x)) :=
  Primrec.option_map hs ((view_mk (Primrec.const []) Primrec.snd).to₂)

@[primrec] theorem pushDomain_rule {A : α → VExpr} {v : α → Option View}
    (hA : Primrec A) (hv : Primrec v) : Primrec (fun x => pushDomain (A x) (v x)) := by
  apply Primrec.option_map hv
  exact (view_mk (Primrec.list_cons.comp (hA.comp Primrec.fst) (view_domains Primrec.snd))
    (view_target Primrec.snd)).to₂

end Rules

/-- Keep each original subexpression beside both parse results. -/
abbrev ParseState := VExpr × Option Spine × Option View

private def parseConst (p : Lean.Name × List VLevel) : ParseState :=
  let s : Spine := ⟨p.1, p.2, []⟩
  (.const p.1 p.2, some s, some ⟨[], s⟩)

private def parseApp (p : ParseState × ParseState) : ParseState :=
  let s := pushSpine p.1.2.1 p.2.1
  (.app p.1.1 p.2.1, s, spineView s)

private def parseLam (p : ParseState × ParseState) : ParseState :=
  (.lam p.1.1 p.2.1, none, none)

private def parseForall (p : ParseState × ParseState) : ParseState :=
  (.forallE p.1.1 p.2.1, none, pushDomain p.1.1 p.2.2.2)

/-- Simultaneous syntax reconstruction, application-spine parsing, and dependent-field parsing. -/
def parseFold : VExpr → ParseState :=
  ExprCoding.fold (id : Unit → Unit)
    (fun _ i => (.bvar i, none, none)) (fun _ u => (.sort u, none, none))
    (fun _ p => parseConst p) (fun _ p => parseApp p) (fun _ p => parseLam p)
    (fun _ p => parseForall p) ()

theorem parseFold_correct (e : VExpr) : parseFold e = (e, spine e, view e) := by
  induction e <;> simp only [parseFold] at * <;> simp only [ExprCoding.fold, id_eq, *] <;> rfl

theorem parseFold_primrec : Primrec parseFold := by
  have h := ExprCoding.fold_primrec ((default, none, none) : ParseState) (id : Unit → Unit)
    (fun _ i => (.bvar i, none, none)) (fun _ u => (.sort u, none, none))
    (fun _ p => parseConst p) (fun _ p => parseApp p) (fun _ p => parseLam p)
    (fun _ p => parseForall p) Primrec.id
    (by primrec) (by primrec) (by unfold parseConst; primrec)
    (by unfold parseApp; primrec) (by unfold parseLam; primrec) (by unfold parseForall; primrec)
  exact h.comp (Primrec.const ()) Primrec.id

theorem spine_primrec : Primrec spine :=
  (Primrec.fst.comp (Primrec.snd.comp parseFold_primrec)).of_eq
    (fun e => congrArg (fun p : ParseState => p.2.1) (parseFold_correct e))

/-- The complete dependent recursive-field view is primitive recursive. -/
theorem view_primrec : Primrec view :=
  (Primrec.snd.comp (Primrec.snd.comp parseFold_primrec)).of_eq
    (fun e => congrArg (fun p : ParseState => p.2.2) (parseFold_correct e))

theorem matchesFamily_primrec : Primrec₂ matchesFamily := by
  have hn : Primrec (fun p : Family × View => p.1.parameters.length) :=
    Primrec.list_length.comp (family_parameters Primrec.fst)
  have ha : Primrec (fun p : Family × View => p.2.target.arguments) :=
    spine_arguments (view_target Primrec.snd)
  have hp : Primrec (fun p : Family × View =>
      p.1.parameters.map (fun x => x.liftN p.2.domains.length)) :=
    Primrec.list_map (family_parameters Primrec.fst)
      ((liftN_rule Primrec.snd
        (Primrec.list_length.comp (view_domains (Primrec.snd.comp Primrec.fst)))
        (Primrec.const 0)).to₂)
  have h : PrimrecRel (fun (f : Family) (v : View) =>
      v.target.name = f.name ∧ v.target.levels = f.levels ∧
      v.target.arguments.take f.parameters.length =
        f.parameters.map (fun p => p.liftN v.domains.length) ∧
      v.target.arguments.length = f.parameters.length + f.numIndices) :=
    (Primrec.eq.comp (spine_name (view_target Primrec.snd)) (family_name Primrec.fst)).and
      ((Primrec.eq.comp (spine_levels (view_target Primrec.snd)) (family_levels Primrec.fst)).and
        ((Primrec.eq.comp (Primrec.list_take.comp hn ha) hp).and
          (Primrec.eq.comp (Primrec.list_length.comp ha)
            (Primrec.nat_add.comp hn (family_numIndices Primrec.fst)))))
  exact h.decide

theorem argument_primrec : Primrec₂ RecursiveFieldParser.argument := by
  exact argument_mk (view_domains Primrec.snd)
    (Primrec.list_drop.comp (Primrec.list_length.comp (family_parameters Primrec.fst))
      (spine_arguments (view_target Primrec.snd)))

section Rules
variable {α : Type*} [Primcodable α]

@[primrec] theorem matchesFamily_rule {f : α → Family} {v : α → View}
    (hf : Primrec f) (hv : Primrec v) :
    Primrec (fun x => matchesFamily (f x) (v x)) := matchesFamily_primrec.comp hf hv

@[primrec] theorem argument_rule {f : α → Family} {v : α → View}
    (hf : Primrec f) (hv : Primrec v) :
    Primrec (fun x => RecursiveFieldParser.argument (f x) (v x)) := argument_primrec.comp hf hv

end Rules

end VibeMath.Research.DependentComputability
