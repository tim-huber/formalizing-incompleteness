import Research.FiniteAdmission

/-!
Add a finite manifest of fresh, well-typed constants to an ordered environment.
Headers are checked in the base environment; entries cannot depend on each
other. This is an object-axiom construction, not a SafeAdmission whitelist rule.
-/

open Lean4Lean

namespace VibeMath.Research.ConstantBatch

open FiniteCertificates

/-- A constant name paired with its universe-parameter count and type, before admission. -/
abbrev Entry := Lean.Name × VConstant

/-- Convert the ordered header manifest into constant objects without adding equations. -/
def objects (entries : List Entry) : List VObject :=
  entries.map fun (name, header) => .const name header

private theorem lookup_absent (entries : List Entry) (base : List VObject) (name : Lean.Name)
    (absent : name ∉ entries.map Prod.fst) :
    lookupConstant (objects entries ++ base) name = lookupConstant base name := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [objects, List.map_cons, List.cons_append, lookupConstant]
    rw [ite_eq_right (Ne.symm absent.1)]
    exact ih absent.2

/-- No names are replaced, and every new header is well typed in the resulting
ordered environment. The list order is preserved exactly. -/
theorem extend (base : List VObject) (entries : List Entry)
    (ordered : (environment base).Ordered)
    (distinct : (entries.map Prod.fst).Nodup)
    (fresh : ∀ entry ∈ entries, lookupConstant base entry.1 = none)
    (typed : ∀ entry ∈ entries, entry.2.WF (environment base)) :
    environment base ≤ environment (objects entries ++ base) ∧
      (environment (objects entries ++ base)).Ordered := by
  induction entries with
  | nil => exact ⟨⟨fun h => h, fun h => h⟩, ordered⟩
  | cons entry entries ih =>
    have hd := List.nodup_cons.mp distinct
    have previous := ih hd.2 (fun e h => fresh e (List.mem_cons_of_mem _ h))
      (fun e h => typed e (List.mem_cons_of_mem _ h))
    have absent : lookupConstant (objects entries ++ base) entry.1 = none :=
      (lookup_absent entries base entry.1 hd.1).trans (fresh entry (by simp))
    have added := FiniteAdmission.addConstant_fresh _ entry.1 entry.2 absent
    exact ⟨VEnv.LE.trans previous.1 (VEnv.addConst_le added),
      .const previous.2 ((typed entry (by simp)).mono previous.1) added⟩

end VibeMath.Research.ConstantBatch
