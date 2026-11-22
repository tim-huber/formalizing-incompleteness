import Research.ArgumentRequestLists
import Research.MutualCallTyping

/-! Derive finite index-certificate requests from actual parsed mutual plans.
Both recursor-header and computation-equation typing use the same construction,
with their precise generated binder contexts. There is no per-call typing oracle.
-/

open Lean4Lean

namespace VibeMath.Research.MutualIndexCertificates

open DependentTelescope DependentArguments DependentMinors MutualHeaders ArgumentRequestLists

/-- Exact recursive-field index obligation in the surrounding generated context. -/
def callRequest (U : Nat) (Γ : List VExpr) (depth : Nat) (p : Plan) (call : Call) (f : Indexed) : Request :=
  (U, context (context Γ p.domains) call.argument.domains,
    DependentTelescope.lift call.argument.domains.length 0
      (DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift depth 0 f.indices)),
    call.argument.indices)

/-- Exactly the family/call pairs used by the generated-plan typing premises. -/
def calls (U : Nat) (Γ : List VExpr) (depth : Nat) (fs : List Indexed) (p : Plan) : List Request :=
  p.calls.flatMap fun call =>
    (fs.filter fun f => decide (call.family = (f.signature depth).expr.liftN p.domains.length)).map
      (callRequest U Γ depth p call)

/-- The constructor's result indices at the same generated binder depth. -/
def resultRequest (U : Nat) (Γ : List VExpr) (depth : Nat) (p : Plan) (f : Indexed) : Request :=
  (U, context Γ p.domains,
    DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift depth 0 f.indices), p.resultIndices)

/-- All result and recursive index requests, extracted from the actual plan. -/
def requests (U : Nat) (Γ : List VExpr) (depth : Nat) (fs : List Indexed) (p : Plan) (f : Indexed) :
    List Request := resultRequest U Γ depth p f :: calls U Γ depth fs p

theorem calls_iff (env : VEnv) (U : Nat) (Γ : List VExpr) (depth : Nat) (fs : List Indexed) (p : Plan) :
    (∀ r ∈ calls U Γ depth fs p, Holds env r) ↔
      ∀ call ∈ p.calls, ∀ f ∈ fs,
        call.family = (f.signature depth).expr.liftN p.domains.length →
          Holds env (callRequest U Γ depth p call f) := by
  constructor
  · intro h call hc f hf he
    apply h
    exact List.mem_flatMap.mpr ⟨call, hc, List.mem_map.mpr
      ⟨f, List.mem_filter.mpr ⟨hf, by simpa using he⟩, rfl⟩⟩
  · intro h r hr
    obtain ⟨call, hc, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hf, he⟩ := List.mem_filter.mp hf
    exact h call hc f hf (by simpa using he)

theorem requests_iff (env : VEnv) (U : Nat) (Γ : List VExpr) (depth : Nat)
    (fs : List Indexed) (p : Plan) (f : Indexed) :
    (∀ r ∈ requests U Γ depth fs p f, Holds env r) ↔
      Holds env (resultRequest U Γ depth p f) ∧
      ∀ call ∈ p.calls, ∀ g ∈ fs,
        call.family = (g.signature depth).expr.liftN p.domains.length →
          Holds env (callRequest U Γ depth p call g) := by
  simp only [requests, List.forall_mem_cons, calls_iff]

/-- Numerical index checking before the generated minor premises are bound. -/
def headerCheck (objects : List VObject) (U : Nat) (Γ : List VExpr) (fs : List Indexed)
    (v : VLevel) (p : Plan) (f : Indexed) (code : Nat) : Bool :=
  ArgumentRequestLists.check objects (requests U (context Γ (motiveDomains fs v)) fs.length fs p f) code

theorem header_sound {objects : List VObject} {U : Nat} {Γ : List VExpr} {fs : List Indexed}
    {v : VLevel} {p : Plan} {f : Indexed} {code : Nat}
    (h : headerCheck objects U Γ fs v p f code = true) :
    Typed (FiniteCertificates.environment objects) U (context (context Γ (motiveDomains fs v)) p.domains)
      (DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift fs.length 0 f.indices))
      p.resultIndices ∧ MutualHeaders.CallIndices (FiniteCertificates.environment objects) U Γ fs v p :=
  (requests_iff ..).mp (ArgumentRequestLists.check_sound h)

/-- No true header-index premises are lost by the numerical certificate format. -/
theorem header_iff (objects : List VObject) (U : Nat) (Γ : List VExpr) (fs : List Indexed)
    (v : VLevel) (p : Plan) (f : Indexed) :
    (∃ code, headerCheck objects U Γ fs v p f code = true) ↔
    Typed (FiniteCertificates.environment objects) U (context (context Γ (motiveDomains fs v)) p.domains)
      (DependentTelescope.lift p.domains.length 0 (DependentTelescope.lift fs.length 0 f.indices))
      p.resultIndices ∧ MutualHeaders.CallIndices (FiniteCertificates.environment objects) U Γ fs v p := by
  unfold headerCheck
  rw [ArgumentRequestLists.check_iff, requests_iff]
  rfl

/-- Numerical checking after all generated motives and minor premises are bound. -/
def equationCheck (objects : List VObject) (U : Nat) (Γ : List VExpr) (entries : List MutualEquations.Entry)
    (v : VLevel) (types : List VExpr) (p : Plan) (f : Indexed) (code : Nat) : Bool :=
  let fs := MutualEquations.families entries
  ArgumentRequestLists.check objects
    (requests U (context Γ (prefixDomains fs v types)) (fs.length + types.length) fs p f) code

theorem equation_sound {objects : List VObject} {U : Nat} {Γ : List VExpr}
    {entries : List MutualEquations.Entry} {v : VLevel} {types : List VExpr} {p : Plan} {f : Indexed} {code : Nat}
    (h : equationCheck objects U Γ entries v types p f code = true) :
    Typed (FiniteCertificates.environment objects) U
      (context (context Γ (prefixDomains (MutualEquations.families entries) v types)) p.domains)
      (DependentTelescope.lift p.domains.length 0
        (DependentTelescope.lift ((MutualEquations.families entries).length + types.length) 0 f.indices))
      p.resultIndices ∧
    MutualEquations.CallIndices (FiniteCertificates.environment objects) U Γ entries v types p :=
  (requests_iff ..).mp (ArgumentRequestLists.check_sound h)

theorem equation_iff (objects : List VObject) (U : Nat) (Γ : List VExpr)
    (entries : List MutualEquations.Entry) (v : VLevel) (types : List VExpr) (p : Plan) (f : Indexed) :
    (∃ code, equationCheck objects U Γ entries v types p f code = true) ↔
    Typed (FiniteCertificates.environment objects) U
      (context (context Γ (prefixDomains (MutualEquations.families entries) v types)) p.domains)
      (DependentTelescope.lift p.domains.length 0
        (DependentTelescope.lift ((MutualEquations.families entries).length + types.length) 0 f.indices))
      p.resultIndices ∧
    MutualEquations.CallIndices (FiniteCertificates.environment objects) U Γ entries v types p := by
  unfold equationCheck
  rw [ArgumentRequestLists.check_iff, requests_iff]
  rfl

end VibeMath.Research.MutualIndexCertificates
