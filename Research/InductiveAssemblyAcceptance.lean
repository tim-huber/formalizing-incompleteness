import Research.InductiveAssembly
import Research.InductiveCertificateMonotonicity

/-! Explicit acceptance conditions for the normalized finite assembly path.
Header-stage index traces need checking only in the source environment: the
same numerical trace survives insertion of the generated recursor headers.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveAssembly

open FiniteCertificates GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations

theorem finish_accepts {objects recursorObjects : List VObject} {U : Nat} {b : Block} {large : Bool}
    {c : IndexCertificate} {types : List VExpr} {eqs : List VDefEq}
    (ht : minors (families (entries U large b)) (InductiveRecursorInputs.constructors U large b) = some types)
    (hh : headerChecks objects U large b c.1 = true)
    (hi : addHeadersFinite objects
      (recursorHeaders (entries U large b) (elimination large) types (parameters U large b) (universes U large)) =
        some recursorObjects)
    (he : equationChecks recursorObjects U large b types c.2 = true)
    (hg : MutualEquations.generate (entries U large b) (elimination large)
      (InductiveRecursorInputs.constructors U large b) (parameters U large b) (universes U large) = some eqs) :
    finish objects U b large c = some (addEquationsFinite recursorObjects eqs) := by
  have hins : addHeaders (environment objects)
      (recursorHeaders (entries U large b) (elimination large) types (parameters U large b) (universes U large)) =
        some (environment recursorObjects) := by
    rw [← addHeadersFinite_correct, hi]
    rfl
  have hh' := headerChecks_mono hh (addHeaders_monotone hins)
  simp [finish, ht, hh, hi, hh', he, hg]

/-- Source preparation and the two generated index checks suffice for the exact generated update. -/
theorem accepts {objects recursorObjects : List VObject} {d : VInductDecl}
    {sourceCertificate : InductivePreparation.Certificate} {p : InductivePreparation.Prepared}
    {c : IndexCertificate} {types : List VExpr} {eqs : List VDefEq}
    (hp : InductivePreparation.prepare objects d sourceCertificate = some p)
    (ht : minors (families (entries d.uvars p.2.1.2.1 p.1))
      (InductiveRecursorInputs.constructors d.uvars p.2.1.2.1 p.1) = some types)
    (hh : headerChecks p.2.2 d.uvars p.2.1.2.1 p.1 c.1 = true)
    (hi : addHeadersFinite p.2.2
      (recursorHeaders (entries d.uvars p.2.1.2.1 p.1) (elimination p.2.1.2.1) types
        (parameters d.uvars p.2.1.2.1 p.1) (universes d.uvars p.2.1.2.1)) = some recursorObjects)
    (he : equationChecks recursorObjects d.uvars p.2.1.2.1 p.1 types c.2 = true)
    (hg : MutualEquations.generate (entries d.uvars p.2.1.2.1 p.1) (elimination p.2.1.2.1)
      (InductiveRecursorInputs.constructors d.uvars p.2.1.2.1 p.1)
      (parameters d.uvars p.2.1.2.1 p.1) (universes d.uvars p.2.1.2.1) = some eqs) :
    assemble objects d (sourceCertificate, c) = some (p.2.1, addEquationsFinite recursorObjects eqs) := by
  simp [assemble, hp, finish_accepts ht hh hi he hg]

end VibeMath.Research.InductiveAssembly
