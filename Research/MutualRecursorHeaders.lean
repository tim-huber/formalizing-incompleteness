import Research.MutualCallTyping
import Research.FreshParameters
import Research.GeneratedPackageLookups

/-! Install the generated mutual recursor headers and derive their actual typing.
This header phase follows the source family/constructor phase. It does not
license the inductive block's equations or replace universe/elimination checks.
-/

open Lean4Lean

namespace VibeMath.Research

namespace MutualEquations

open MutualHeaders DependentTelescope DependentArguments DependentMinors

/-- Close each generated recursor header over the same shared parameter telescope. -/
def recursorHeaders (entries : List Entry) (v : VLevel) (types parameters : List VExpr) (U : Nat) :
    List (Lean.Name × VConstant) :=
  entries.map fun entry => (entry.2.1, ⟨U, foralls parameters (header (families entries) v entry.1 types)⟩)

/-- All generated recursor headers are typed before any of them is installed. -/
theorem recursorHeaders_wf {env : VEnv} {U : Nat} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (parameters : List VExpr)
    (hw : WellFormed env U [] parameters) (hv : v.WF U)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hf : ∀ f ∈ families entries, f.family.Typed env U (context [] parameters))
    {cs : List MutualHeaders.Constructor} {types : List VExpr}
    (hc : ∀ c ∈ cs, c.IndexInputs env U (context [] parameters) (families entries) v)
    (ht : minors (families entries) cs = some types) :
    ∀ entry ∈ recursorHeaders entries v types parameters U, entry.2.WF env := by
  intro entry he
  obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp he
  have hΓ := hw.onCtx (show OnCtx [] (env.IsType U) from trivial)
  have hm := motiveDomains_wellFormed henv hΓ (families entries) v hv hf
  apply foralls_typed hw
  apply foralls_typed hm
  apply hypotheses_typed henv types
    (minors_typed henv hΓ (families entries) v hv hn hf
      (fun c hmem => (hc c hmem).obligations henv hn) ht)
  exact MutualRecursors.recursorType_typed henv (hm.onCtx hΓ)
    (motive_typed _ _ v hn (List.mem_map.mpr ⟨e, hmem, rfl⟩))

/-- Successful insertion of the computed header phase is a chronological typed update. -/
theorem recursorHeaders_typed {env env' : VEnv} {U : Nat} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (parameters : List VExpr)
    (hw : WellFormed env U [] parameters) (hv : v.WF U)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hf : ∀ f ∈ families entries, f.family.Typed env U (context [] parameters))
    {cs : List MutualHeaders.Constructor} {types : List VExpr}
    (hc : ∀ c ∈ cs, c.IndexInputs env U (context [] parameters) (families entries) v)
    (ht : minors (families entries) cs = some types)
    (h : GeneratedPackage.addHeaders env (recursorHeaders entries v types parameters U) = some env') :
    GeneratedPackage.TypedHeaders env (recursorHeaders entries v types parameters U) env' :=
  GeneratedPackage.addHeaders_typed (recursorHeaders_wf henv entries v parameters hw hv hn hf hc ht) h

/-- Literal shared parameters and declaration-universe arguments fix how headers are used. -/
def CanonicalArguments (entries : List Entry) (parameters : List VExpr) (U : Nat) : Prop :=
  ∀ entry ∈ entries, entry.1.parameters = freshVariables parameters.length ∧ entry.2.2 = VLevel.params U

/-- Check the literal shared-variable and declaration-universe application data. -/
def canonicalCheck (entries : List Entry) (parameters : List VExpr) (U : Nat) : Bool :=
  entries.all fun entry => decide
    (entry.1.parameters = freshVariables parameters.length ∧ entry.2.2 = VLevel.params U)

theorem canonicalCheck_iff (entries : List Entry) (parameters : List VExpr) (U : Nat) :
    canonicalCheck entries parameters U = true ↔ CanonicalArguments entries parameters U := by
  simp only [canonicalCheck, List.all_eq_true, decide_eq_true_eq, CanonicalArguments]

/-- Exact installed header lookups imply the recursor typing used by equation generation. -/
theorem recursors_typed_of_lookup {env : VEnv} {U : Nat} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (types parameters : List VExpr)
    (ha : CanonicalArguments entries parameters U)
    (hh : ∀ entry ∈ recursorHeaders entries v types parameters U,
      env.constants entry.1 = some entry.2) :
    RecursorsTyped env U (context [] parameters) entries v types := by
  intro entry he
  have hc := hh _ (List.mem_map.mpr ⟨entry, he, rfl⟩)
  have hconst := VEnv.HasType.const0 hc (henv.constWF hc)
  have happ := applyFresh_typed henv hconst
  obtain ⟨hp, hl⟩ := ha entry he
  simpa only [Recursor.term, hp, hl, applyFresh_eq, VExpr.liftN] using happ

/-- Recursor typing follows from actual package insertion, not an extra typing assumption. -/
theorem recursors_typed_of_insert {env env' : VEnv} {U : Nat} (henv' : env'.Ordered)
    (entries : List Entry) (v : VLevel) (types parameters : List VExpr)
    (ha : CanonicalArguments entries parameters U)
    (h : GeneratedPackage.addHeaders env (recursorHeaders entries v types parameters U) = some env') :
    RecursorsTyped env' U (context [] parameters) entries v types :=
  recursors_typed_of_lookup henv' entries v types parameters ha (GeneratedPackage.addHeaders_lookup h)

/-- Generated equations need no recursor-typing assumption once the exact generated
headers have been inserted. Source/index obligations remain explicit. -/
theorem generate_typed_of_insert {base env : VEnv} {U : Nat} (henv : env.Ordered)
    (entries : List Entry) (v : VLevel) (cs : List MutualHeaders.Constructor)
    (parameters types : List VExpr) (hw : WellFormed env U [] parameters) (hv : v.WF U)
    (hn : ((families entries).map Indexed.name).Nodup)
    (hf : ∀ f ∈ families entries, f.family.Typed env U (context [] parameters))
    (hh : ∀ c ∈ cs, c.IndexInputs env U (context [] parameters) (families entries) v)
    (hc : ∀ c ∈ cs, ConstructorIndexInputs env U (context [] parameters) entries v types c)
    (ha : CanonicalArguments entries parameters U)
    (ht : minors (families entries) cs = some types)
    (hi : GeneratedPackage.addHeaders base (recursorHeaders entries v types parameters U) = some env)
    {eqs : List VDefEq} (h : generate entries v cs parameters U = some eqs) :
    ∀ eqn ∈ eqs, eqn.WF env := by
  apply generate_typed_from_indices henv entries v cs parameters hw hv hn hf hh
  · intro ts hts
    have heq : ts = types := Option.some.inj (hts.symm.trans ht)
    subst ts
    exact recursors_typed_of_insert henv entries v types parameters ha hi
  · intro ts hts
    have heq : ts = types := Option.some.inj (hts.symm.trans ht)
    subst ts
    exact hc
  · exact h

end MutualEquations

end VibeMath.Research
