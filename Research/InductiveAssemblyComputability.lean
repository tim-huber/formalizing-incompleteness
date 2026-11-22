import Research.InductiveAssembly
import Research.InductivePreparationComputability
import Research.InductiveGeneratedComputability
import Research.MutualRecursorHeaderComputability

/-! The complete certified normalized inductive update is primitive recursive. -/

open Lean4Lean

namespace VibeMath.Research.InductiveAssembly

open GeneratedPackage InductiveSourceParser InductiveRecursorInputs
open InductiveGeneratedCertificates MutualHeaders MutualEquations MutualEquationComputability

/-- Source environment and parsed interfaces, with the computed settings and two index traces. -/
abbrev FinishInput := List VObject × (Settings × Block) × IndexCertificate

theorem finish_primrec : Primrec (fun p : FinishInput =>
    finish p.1 p.2.1.1.1 p.2.1.2 p.2.1.1.2 p.2.2) := by
  unfold finish
  apply Primrec.option_bind (MutualHeaderComputability.minors_primrec.comp
    (families_rule (entries_primrec.comp (Primrec.fst.comp Primrec.snd)))
    (constructors_primrec.comp (Primrec.fst.comp Primrec.snd)))
  have hh : Primrec (fun p : FinishInput × List VExpr => (p.1.1, p.1.2.1, p.1.2.2.1)) := by primrec
  apply Primrec.ite (Primrec.eq.comp (headerChecks_primrec.comp hh) (Primrec.const true))
  · have hr : Primrec (fun p : FinishInput × List VExpr =>
        (entries p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2, elimination p.1.2.1.1.2,
          p.2, parameters p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2,
          universes p.1.2.1.1.1 p.1.2.1.1.2)) :=
      (entries_primrec.comp (by primrec)).pair
        ((elimination_primrec.comp (by primrec)).pair (Primrec.snd.pair
          ((parameters_primrec.comp (by primrec)).pair (universes_primrec.comp (by primrec) (by primrec)))))
    apply Primrec.option_bind (addHeadersFinite_primrec.comp
      (Primrec.fst.comp Primrec.fst) (recursorHeaders_primrec.comp hr))
    have hh' : Primrec (fun p : (FinishInput × List VExpr) × List VObject =>
        (p.2, p.1.1.2.1, p.1.1.2.2.1)) := by primrec
    have he : Primrec (fun p : (FinishInput × List VExpr) × List VObject =>
        (p.2, p.1.1.2.1, p.1.2, p.1.1.2.2.2)) := by primrec
    apply Primrec.ite (Primrec.eq.comp
      (Primrec.and.comp (headerChecks_primrec.comp hh') (equationChecks_primrec.comp he)) (Primrec.const true))
    · have hb : Primrec (fun p : (FinishInput × List VExpr) × List VObject => p.1.1.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      have hU := Primrec.fst.comp (Primrec.fst.comp hb)
      have hl := Primrec.snd.comp (Primrec.fst.comp hb)
      have hg : Primrec (fun p : (FinishInput × List VExpr) × List VObject =>
          (entries p.1.1.2.1.1.1 p.1.1.2.1.1.2 p.1.1.2.1.2,
            elimination p.1.1.2.1.1.2,
            InductiveRecursorInputs.constructors p.1.1.2.1.1.1 p.1.1.2.1.1.2 p.1.1.2.1.2,
            parameters p.1.1.2.1.1.1 p.1.1.2.1.1.2 p.1.1.2.1.2,
            universes p.1.1.2.1.1.1 p.1.1.2.1.1.2)) :=
        (entries_primrec.comp hb).pair ((elimination_primrec.comp hl).pair
          ((InductiveRecursorInputs.constructors_primrec.comp hb).pair
            ((parameters_primrec.comp hb).pair (universes_primrec.comp hU hl))))
      apply Primrec.option_bind (generate_primrec.comp hg)
      exact Primrec.option_some.comp (addEquationsFinite_primrec.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd)
    · exact Primrec.const none
  · exact Primrec.const none

/-- Finite starting environment, complete source declaration, and assembly certificates. -/
abbrev Input := List VObject × VInductDecl × Certificate

theorem assemble_primrec : Primrec (fun p : Input => assemble p.1 p.2.1 p.2.2) := by
  unfold assemble
  have hp : Primrec (fun p : Input => (p.1, p.2.1, p.2.2.1)) := by primrec
  apply Primrec.option_bind (InductivePreparation.prepare_primrec.comp hp)
  have hf : Primrec (fun p : Input × InductivePreparation.Prepared =>
      (p.2.2.2, ((p.1.2.1.uvars, p.2.2.1.2.1), p.2.1), p.1.2.2.2)) := by
    apply Primrec.pair (by primrec)
    exact (((declarationUniverses (by primrec)).pair (by primrec)).pair (by primrec)).pair (by primrec)
  apply Primrec.option_bind (finish_primrec.comp hf)
  exact Primrec.option_some.comp (by primrec)

end VibeMath.Research.InductiveAssembly
