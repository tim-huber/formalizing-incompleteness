import Research.ArgumentBatchCertificates
import Research.InductiveGeneratedCertificates

/-! Exact ordinary-typing specifications for complete generated index checks.
Each stage uses one shared numerical trace for all constructors, without losing
any finite collection of true dependent argument obligations.
-/

open Lean4Lean

namespace VibeMath.Research.InductiveGeneratedCertificates

open DependentTelescope MutualHeaders MutualEquations InductiveSourceParser
open InductiveRecursorInputs FiniteCertificates ArgumentRequestLists

/-- Extract all header-stage argument requests from the actual target family and constructor plan. -/
def headerRequests (U : Nat) (Γ : List VExpr) (fs : List Indexed) (v : VLevel)
    (c : MutualHeaders.Constructor) : Option (List Request) :=
  (fs[c.familyIndex]?).bind fun f => (planFor fs c f).map fun p =>
    MutualIndexCertificates.requests U (context Γ (motiveDomains fs v)) fs.length fs p f

/-- Extract all equation-stage argument requests after motives and minor premises are bound. -/
def equationRequests (U : Nat) (Γ : List VExpr) (es : List Entry) (v : VLevel)
    (types : List VExpr) (c : MutualHeaders.Constructor) : Option (List Request) :=
  let fs := families es
  (fs[c.familyIndex]?).bind fun f => (plan es v types c f).map fun p =>
    MutualIndexCertificates.requests U (context Γ (prefixDomains fs v types))
      (fs.length + types.length) fs p f

theorem headerConstructor_eq (objects : List VObject) (U : Nat) (Γ : List VExpr)
    (fs : List Indexed) (v : VLevel) (c : MutualHeaders.Constructor) (code : Nat) :
    headerConstructor objects U Γ fs v c code =
      ((headerRequests U Γ fs v c).map (fun rs => ArgumentRequestLists.check objects rs code)).getD false := by
  unfold headerConstructor headerRequests
  cases hf : fs[c.familyIndex]? with
  | none => rfl
  | some f =>
    simp only [Option.bind_some]
    cases planFor fs c f <;> rfl

theorem equationConstructor_eq (objects : List VObject) (U : Nat) (Γ : List VExpr)
    (es : List Entry) (v : VLevel) (types : List VExpr) (c : MutualHeaders.Constructor) (code : Nat) :
    equationConstructor objects U Γ es v types c code =
      ((equationRequests U Γ es v types c).map (fun rs => ArgumentRequestLists.check objects rs code)).getD false := by
  unfold equationConstructor equationRequests MutualIndexCertificates.equationCheck
  dsimp only
  generalize hfs : families es = fs
  cases hf : fs[c.familyIndex]? with
  | none => rfl
  | some f =>
    simp only [Option.bind_some]
    cases plan es v types c f <;> rfl

/-- Every constructor plan exists and all its extracted requests hold in the ordinary core judgment. -/
def RequestsHold (env : VEnv) (cs : List MutualHeaders.Constructor)
    (requests : MutualHeaders.Constructor → Option (List Request)) : Prop :=
  ∀ c ∈ cs, ∃ rs, requests c = some rs ∧ ∀ r ∈ rs, Holds env r

/-- Distinct family names and all ordinary header-stage dependent-index obligations. -/
def HeaderObligations (env : VEnv) (U : Nat) (large : Bool) (b : Block) : Prop :=
  ((families (entries U large b)).map Indexed.name).Nodup ∧
    RequestsHold env (InductiveRecursorInputs.constructors U large b)
      (headerRequests (universes U large) (context [] (parameters U large b))
        (families (entries U large b)) (elimination large))

/-- All ordinary equation-stage dependent-index obligations in the recursor environment. -/
def EquationObligations (env : VEnv) (U : Nat) (large : Bool) (b : Block) (types : List VExpr) : Prop :=
  RequestsHold env (InductiveRecursorInputs.constructors U large b)
    (equationRequests (universes U large) (context [] (parameters U large b))
      (entries U large b) (elimination large) types)

private theorem partial_sound {objects : List VObject} {rs : Option (List Request)} {code : Nat}
    (h : (rs.map (fun qs => ArgumentRequestLists.check objects qs code)).getD false = true) :
    ∃ qs, rs = some qs ∧ ∀ r ∈ qs, Holds (environment objects) r := by
  cases rs with
  | none => cases h
  | some qs => exact ⟨qs, rfl, ArgumentRequestLists.check_sound h⟩

theorem headerChecks_sound {objects : List VObject} {U : Nat} {large : Bool} {b : Block} {code : Nat}
    (h : headerChecks objects U large b code = true) : HeaderObligations (environment objects) U large b := by
  refine ⟨headerChecks_nodup h, ?_⟩
  intro c hc
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c hc
  rw [headerConstructor_eq] at ht
  exact partial_sound ht

theorem headerChecks_complete {objects : List VObject} {U : Nat} {large : Bool} {b : Block}
    (h : HeaderObligations (environment objects) U large b) :
    ∃ code, headerChecks objects U large b code = true := by
  obtain ⟨code, hc⟩ := partial_batch_complete h.2
  refine ⟨code, Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, List.all_eq_true.mpr ?_⟩⟩
  intro c hm
  rw [headerConstructor_eq]
  exact hc c hm

/-- One header-stage trace exists exactly for the ordinary finite index obligations. -/
theorem headerChecks_iff (objects : List VObject) (U : Nat) (large : Bool) (b : Block) :
    (∃ code, headerChecks objects U large b code = true) ↔ HeaderObligations (environment objects) U large b :=
  ⟨fun ⟨_, h⟩ => headerChecks_sound h, headerChecks_complete⟩

theorem equationChecks_sound {objects : List VObject} {U : Nat} {large : Bool} {b : Block}
    {types : List VExpr} {code : Nat} (h : equationChecks objects U large b types code = true) :
    EquationObligations (environment objects) U large b types := by
  intro c hc
  have ht := List.all_eq_true.mp h c hc
  rw [equationConstructor_eq] at ht
  exact partial_sound ht

theorem equationChecks_complete {objects : List VObject} {U : Nat} {large : Bool} {b : Block}
    {types : List VExpr} (h : EquationObligations (environment objects) U large b types) :
    ∃ code, equationChecks objects U large b types code = true := by
  obtain ⟨code, hc⟩ := partial_batch_complete h
  refine ⟨code, List.all_eq_true.mpr ?_⟩
  intro c hm
  rw [equationConstructor_eq]
  exact hc c hm

/-- One equation-stage trace exists exactly for the ordinary finite index obligations. -/
theorem equationChecks_iff (objects : List VObject) (U : Nat) (large : Bool) (b : Block) (types : List VExpr) :
    (∃ code, equationChecks objects U large b types code = true) ↔
      EquationObligations (environment objects) U large b types :=
  ⟨fun ⟨_, h⟩ => equationChecks_sound h, equationChecks_complete⟩

end VibeMath.Research.InductiveGeneratedCertificates
