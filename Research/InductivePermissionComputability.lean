import Research.InductivePermissions
import Research.InductiveFieldComputability
import Research.MutualIndexComputability

/-! Effective validation of source-derived field metadata and elimination permissions. -/

open Lean4Lean

namespace VibeMath.Research.InductivePermissions

open InductiveSourceParser InductiveElimination MutualHeaderCoding

/-- Fixed field-typing environment and context, with the remaining constructor certificates. -/
abbrev State := List VObject × Nat × List VExpr × Certificate

private def enter (s : State) (_ : MutualHeaders.Constructor) : State :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.tail)

private def finish (s : State) : Option (List Shape) :=
  if s.2.2.2 = [] then some [] else none

private def join (s : State) (c : MutualHeaders.Constructor) (rest : Option (List Shape)) :
    Option (List Shape) := do
  let proof ← s.2.2.2.head?
  let shape ← InductiveFieldCertificates.metadata s.1 s.2.1 s.2.2.1 c.type proof
  let shapes ← rest
  return shape :: shapes

theorem collect_primrec : Primrec (fun p : State × List MutualHeaders.Constructor =>
    collect p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2) := by
  have he : Primrec₂ enter := by
    unfold enter
    exact (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.list_tail.comp (by primrec))))
  have hb : Primrec finish :=
    Primrec.ite (Primrec.eq.comp (by primrec) (Primrec.const []))
      (Primrec.const (some [])) (Primrec.const none)
  have hj : Primrec (fun p : State × MutualHeaders.Constructor × Option (List Shape) =>
      join p.1 p.2.1 p.2.2) := by
    unfold join
    apply Primrec.option_bind (Primrec.list_head?.comp (by primrec))
    have ha : Primrec (fun p : (State × MutualHeaders.Constructor × Option (List Shape)) ×
        List InductiveFieldCertificates.Certificate =>
        ((p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.2), p.1.2.1.type)) :=
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
            Primrec.snd))).pair (constructor_type (by primrec))
    apply Primrec.option_bind (InductiveFieldCertificates.metadata_primrec.comp ha)
    apply Primrec.option_bind (by primrec)
    exact Primrec.option_some.comp
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h := ListStateRecursion.run_primrec enter finish join he hb hj
  apply (h.comp Primrec.snd Primrec.fst).of_eq
  rintro ⟨⟨objects, U, Γ, proofs⟩, cs⟩
  induction cs generalizing proofs with
  | nil => cases proofs <;> rfl
  | cons c cs ih =>
    cases proofs <;> simp only [ListStateRecursion.run, enter, join, List.head?_nil,
      List.head?_cons, List.tail_cons, collect, ih, Option.bind_eq_bind, Option.bind_none, Option.bind_some]

private theorem all_rule {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {p : α → β → Bool} (hx : Primrec xs) (hp : Primrec₂ p) :
    Primrec (fun a => (xs a).all (p a)) := by
  have h : PrimrecRel (fun b a => p a b = true) :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  apply Primrec.of_eq (h.forall_mem_list.comp hx Primrec.id).decide
  intro a
  apply Bool.eq_iff_iff.mpr
  simp

theorem uniform_primrec : Primrec₂ uniform :=
  all_rule Primrec.snd
    (LevelSmallModel.normalizer_check_primrec.comp (indexed_level (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)).to₂

/-- The finite environment, original universe count, parsed source block, and field certificates. -/
abbrev Input := List VObject × Nat × Block × Certificate

theorem validate_primrec : Primrec (fun p : Input => validate p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold validate
  apply Primrec.option_bind (Primrec.list_head?.comp (by primrec))
  have ha : Primrec (fun p : Input × Group =>
      ((p.1.1, p.1.2.1, DependentTelescope.context [] p.1.2.2.1.1, p.1.2.2.2),
        p.1.2.2.1.2.flatMap Prod.snd)) := by
    apply Primrec.pair
    · exact (Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((MutualIndexCertificates.context_rule (Primrec.const []) (by primrec)).pair (by primrec)))
    · exact Primrec.list_flatMap (by primrec) (Primrec.snd.comp₂ Primrec₂.right)
  apply Primrec.option_bind (collect_primrec.comp ha)
  have hu : Primrec (fun p : (Input × Group) × List Shape => p.1.2.1.level) :=
    indexed_level (by primrec)
  have hbound : Primrec (fun p : (Input × Group) × List Shape =>
      p.2.all (InductiveFieldCertificates.bounds p.1.2.1.level)) :=
    all_rule Primrec.snd (InductiveFieldCertificates.bounds_primrec.comp
      (hu.comp Primrec.fst) Primrec.snd).to₂
  apply Primrec.ite (Primrec.eq.comp
    (Primrec.and.comp (uniform_primrec.comp hu (by primrec)) hbound) (Primrec.const true))
  · have hm : Primrec (fun p : (Input × Group) × List Shape =>
        (p.1.2.1.level, p.1.1.2.2.1.2.length, p.2)) :=
      hu.pair ((Primrec.list_length.comp (by primrec)).pair Primrec.snd)
    exact Primrec.option_some.comp (Primrec.snd.pair
      ((largeEliminator_primrec.comp hm).pair (kTarget_primrec.comp hm)))
  · exact Primrec.const none

end VibeMath.Research.InductivePermissions
