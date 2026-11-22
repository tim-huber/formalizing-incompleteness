import Research.MutualHeaderTyping
import Research.MutualHeaderComputability
import Research.MinorTelescopes

/-! Expose and type the complete generated motive-and-minor binder prefix. -/

open Lean4Lean

namespace VibeMath.Research.MutualHeaders

open DependentTelescope

/-- Literal binder domains shared by every recursor and closed computation equation. -/
def prefixDomains (fs : List Indexed) (v : VLevel) (types : List VExpr) : List VExpr :=
  motiveDomains fs v ++ MinorTelescopes.domains types 0

/-- Extract the complete shared prefix from the actual generated minor premises. -/
def generatePrefix (fs : List Indexed) (v : VLevel) (cs : List Constructor) : Option (List VExpr) :=
  (minors fs cs).map (prefixDomains fs v)

/-- Generated headers use exactly the shared prefix, followed by the weakened indexed result. -/
theorem header_eq_prefix (fs : List Indexed) (v : VLevel) (f : Indexed) (types : List VExpr) :
    header fs v f types = foralls (prefixDomains fs v types) ((resultType fs f).liftN types.length) := by
  rw [header, MinorTelescopes.hypotheses_eq_foralls, prefixDomains, foralls_append]

theorem generatePrefix_length {fs : List Indexed} {v : VLevel} {cs : List Constructor}
    {ds : List VExpr} (h : generatePrefix fs v cs = some ds) : ds.length = fs.length + cs.length := by
  obtain ⟨types, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [prefixDomains, List.length_append, motiveDomains_length, MinorTelescopes.domains_length,
    minors_length ht]

/-- The entire generated motive/minor prefix is well-formed before equations are installed. -/
theorem generatePrefix_wellFormed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (fs : List Indexed) (v : VLevel) (hv : v.WF U)
    (hn : (fs.map Indexed.name).Nodup) (hf : ∀ f ∈ fs, f.family.Typed env U Γ)
    {cs : List Constructor} {ds : List VExpr} (hc : ∀ c ∈ cs, c.Obligations env U Γ fs v)
    (h : generatePrefix fs v cs = some ds) : WellFormed env U Γ ds := by
  obtain ⟨types, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  apply (wellFormed_append _ _).mpr
  exact ⟨motiveDomains_wellFormed henv hΓ fs v hv hf,
    MinorTelescopes.domains_wellFormed henv types (minors_typed henv hΓ fs v hv hn hf hc ht)⟩

theorem generatePrefix_primrec : Primrec (fun p : List Indexed × VLevel × List Constructor =>
    generatePrefix p.1 p.2.1 p.2.2) := by
  apply Primrec.option_map (MutualHeaderComputability.minors_primrec.comp Primrec.fst
    (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_append.comp
    (MutualHeaderComputability.motiveDomains_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (MinorTelescopes.domains_primrec.comp Primrec.snd (Primrec.const 0))).to₂

end VibeMath.Research.MutualHeaders
