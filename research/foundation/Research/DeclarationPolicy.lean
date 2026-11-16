import Research.LeanSyntax
import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Typing.Lemmas
import Lean4Lean.Theory.Meta

/-!
# Declaration policy for the intended safe classical theory

Lean4Lean's raw VDecl.WF relation also models unsafe mutual recursion. It is
therefore too broad to serve as the target merely by filtering axiom names.
The executable addMutual rejects safe recursive blocks; safe mathematical
recursion reaches the kernel through checked terms using recursors.

This policy allows exactly the standard choice, propext, and Quot.sound axioms,
with their full types and universe counts. Quotient initialization introduces
the four quotient primitives and their computation rule; Quot.sound is a
separate axiom in Lean's Prelude. Raw mutualDef blocks are excluded. A concrete
standard starting environment and its admissible history remain to be built.

The upstream Theory.Inductive definitions contain placeholders at our pin.
This file deliberately does not import Typing.Env, which depends on them. The
recursive-block counterexample below states the raw rule's premises directly
using completed definitions, rather than claiming a checked VEnv.WF theorem.
-/

open Lean4Lean

namespace VibeMath.Research.DeclarationPolicy

open LeanSyntax

/-- The core signature `∀ a b : Prop, (a ↔ b) → a = b` of propositional extensionality. -/
def propExtType : VExpr :=
  .forallE (.sort .zero) (.forallE (.sort .zero)
    (.forallE (binary ``Iff (.bvar 1) (.bvar 0))
      (.app (.app (.app (.const ``Eq [.succ .zero]) (.sort .zero)) (.bvar 2)) (.bvar 1))))

/-- The universe-polymorphic choice signature `∀ α : Sort u, Nonempty α → α`. -/
def choiceType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.app (.const ``Nonempty [.param 0]) (.bvar 0)) (.bvar 1))

/-- The exact name, zero universe parameters, and type allowed for the `propext` axiom. -/
def propExtAxiom : VConstVal :=
  { name := ``propext, uvars := 0, type := propExtType }

/-- The exact name, one universe parameter, and type allowed for `Classical.choice`. -/
def choiceAxiom : VConstVal :=
  { name := ``Classical.choice, uvars := 1, type := choiceType }

/-- Core type of native `Quot.sound`; this records its signature, not an admission proof. -/
def quotSoundType : VExpr := (vconst(type_of% @Quot.sound)).type

/-- The exact name, one universe parameter, and native type allowed for `Quot.sound`. -/
def quotSoundAxiom : VConstVal :=
  { name := ``Quot.sound, uvars := 1, type := quotSoundType }

/-- The header is exactly one of the three permitted classical axioms; matching only its name is
insufficient. -/
def AllowedAxiom (ci : VConstVal) : Prop :=
  ci = propExtAxiom ∨ ci = choiceAxiom ∨ ci = quotSoundAxiom

/-- The declaration-kind policy: restrict axioms and forbid raw mutual definitions. Other kinds
still require their separate admission obligations. -/
def Allowed : VDecl → Prop
  | .axiom ci => AllowedAxiom ci
  | .mutualDef _ => False
  | .def _ | .opaque _ | .example _ | .quot | .induct _ => True

theorem no_raw_mutual (definitions : List VDefVal) :
    ¬ Allowed (.mutualDef definitions) := id

/-- Check the whole declaration, rather than trusting a familiar name. -/
theorem allowedAxiom_name {ci : VConstVal} (h : AllowedAxiom ci) :
    ci.name = ``propext ∨ ci.name = ``Classical.choice ∨ ci.name = ``Quot.sound := by
  rcases h with rfl | rfl | rfl <;> simp [propExtAxiom, choiceAxiom, quotSoundAxiom]

theorem no_sorry_axiom {ci : VConstVal} (h : AllowedAxiom ci) : ci.name ≠ ``sorryAx := by
  rcases h with rfl | rfl | rfl <;> decide

/- A counterexample to using raw well-formedness as a safety policy. -/

/-- A negative example of a purported proof of falsehood whose body references its own name. -/
def circularProof (name : Lean.Name) : VDefVal :=
  { name := name, uvars := 0, type := falseExpr, value := .const name [] }

/-- Raw mutual recursion can introduce `loop : False := loop`. This theorem
concerns the permissive model relation, not acceptance by Lean's safe kernel. -/
theorem circular_block_proves_false {env : VEnv} (name : Lean.Name)
    (fresh : env.constants name = none)
    (falseTyped : env.HasType 0 [] falseExpr (.sort .zero)) :
    ∃ middle : VEnv,
      env.addConst name (circularProof name).toVConstant = some middle ∧
      (circularProof name).toVConstant.WF env ∧
      middle.HasType 0 [] (circularProof name).value (circularProof name).type ∧
      middle.HasType 0 [] (.const name []) falseExpr := by
  let middle : VEnv :=
    { env with constants := fun n => if name = n then some ⟨0, falseExpr⟩ else env.constants n }
  have added : env.addConst name ⟨0, falseExpr⟩ = some middle := by
    simp [VEnv.addConst, fresh, middle]
  have registered : middle.constants name = some ⟨0, falseExpr⟩ := by simp [middle]
  have loopTyped : middle.HasType 0 [] (.const name []) falseExpr :=
    .constDF registered (by simp) (by simp) rfl .nil
  exact ⟨middle, added, ⟨.zero, falseTyped⟩, loopTyped, loopTyped⟩

#print axioms no_raw_mutual
#print axioms circular_block_proves_false

end VibeMath.Research.DeclarationPolicy
