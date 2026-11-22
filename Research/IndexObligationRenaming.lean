import Research.MutualEquationRenaming
import Research.InductiveIndexCoverage

/-! Transport ordinary index-typing obligations extracted from generated plans.
The proof follows actual selected calls and uses injectivity to recover the
original family match; it does not assume preservation of a certificate code. -/

open Lean4Lean

namespace VibeMath.Research.InductiveRenaming

open ConstantRenaming MutualHeaders MutualEquations ArgumentRequestLists MutualIndexCertificates

/-- Rename the context, dependent domains, and arguments of an index request. -/
def request (ρ : Lean.Name → Lean.Name) (r : Request) : Request :=
  (r.1, r.2.1.map (expr ρ), r.2.2.1.map (expr ρ), r.2.2.2.map (expr ρ))

variable (ρ : Equiv.Perm Lean.Name)

theorem request_holds {env : VEnv} {r : Request} (h : Holds env r) :
    Holds (environment ρ env) (request ρ r) := DependentRenaming.typed ρ (maps ρ env) h

theorem result_request (U depth : Nat) (Γ : List VExpr) (p : DependentMinors.Plan) (f : Indexed) :
    resultRequest U (Γ.map (expr ρ)) depth (RecursiveRenaming.plan ρ p) (indexed ρ f) =
      request ρ (resultRequest U Γ depth p f) := by
  simp only [resultRequest, request, RecursiveRenaming.plan, indexed, List.length_map,
    DependentRenaming.context, DependentRenaming.lift]

theorem call_request (U depth : Nat) (Γ : List VExpr) (p : DependentMinors.Plan)
    (c : DependentMinors.Call) (f : Indexed) :
    callRequest U (Γ.map (expr ρ)) depth (RecursiveRenaming.plan ρ p) (RecursiveRenaming.call ρ c)
      (indexed ρ f) = request ρ (callRequest U Γ depth p c f) := by
  simp only [callRequest, request, RecursiveRenaming.plan, RecursiveRenaming.call,
    RecursiveRenaming.argument, indexed, List.length_map, DependentRenaming.context, DependentRenaming.lift]

theorem requests_hold {env : VEnv} {U depth : Nat} {Γ : List VExpr} {fs : List Indexed}
    {p : DependentMinors.Plan} {f : Indexed} (h : ∀ r ∈ requests U Γ depth fs p f, Holds env r) :
    ∀ r ∈ requests U (Γ.map (expr ρ)) depth (fs.map (indexed ρ)) (RecursiveRenaming.plan ρ p)
      (indexed ρ f), Holds (environment ρ env) r := by
  obtain ⟨hresult, hcalls⟩ := (requests_iff ..).mp h
  apply (requests_iff ..).mpr
  constructor
  · rw [result_request]
    exact request_holds ρ hresult
  · intro c hc g hg he
    obtain ⟨c, hcmem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨g, hgmem, rfl⟩ := List.mem_map.mp hg
    have he' : c.family = (g.signature depth).expr.liftN p.domains.length := by
      apply RecursiveRenaming.expr_injective ρ
      simpa only [RecursiveRenaming.call, RecursiveRenaming.plan, List.length_map,
        signature, ← RecursiveRenaming.family_expr, ConstantRenaming.liftN] using he
    rw [call_request]
    exact request_holds ρ (hcalls c hcmem g hgmem he')

theorem header_requests {env : VEnv} {U : Nat} {Γ : List VExpr} {fs : List Indexed} {v : VLevel}
    {c : Constructor} {rs : List Request} (hr : InductiveGeneratedCertificates.headerRequests U Γ fs v c = some rs)
    (hh : ∀ r ∈ rs, Holds env r) :
    ∃ rs', InductiveGeneratedCertificates.headerRequests U (Γ.map (expr ρ)) (fs.map (indexed ρ)) v
      (constructor ρ c) = some rs' ∧ ∀ r ∈ rs', Holds (environment ρ env) r := by
  obtain ⟨f, hf, htail⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp htail
  refine ⟨requests U ((DependentTelescope.context Γ (motiveDomains fs v)).map (expr ρ))
    fs.length (fs.map (indexed ρ)) (RecursiveRenaming.plan ρ p) (indexed ρ f), ?_, requests_hold ρ hh⟩
  simp only [InductiveGeneratedCertificates.headerRequests, constructor_index, List.getElem?_map,
    hf, Option.map_some, Option.bind_some, plan_for ρ hp, motive_domains,
    ← DependentRenaming.context, List.length_map]

theorem equation_requests {env : VEnv} {U : Nat} {Γ : List VExpr} {es : List Entry} {v : VLevel}
    {types : List VExpr} {c : Constructor} {rs : List Request}
    (hr : InductiveGeneratedCertificates.equationRequests U Γ es v types c = some rs)
    (hh : ∀ r ∈ rs, Holds env r) :
    ∃ rs', InductiveGeneratedCertificates.equationRequests U (Γ.map (expr ρ)) (es.map (entry ρ)) v
      (types.map (expr ρ)) (constructor ρ c) = some rs' ∧ ∀ r ∈ rs', Holds (environment ρ env) r := by
  obtain ⟨f, hf, htail⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp htail
  refine ⟨requests U ((DependentTelescope.context Γ (prefixDomains (MutualEquations.families es) v types)).map (expr ρ))
    ((MutualEquations.families es).length + types.length) ((MutualEquations.families es).map (indexed ρ))
    (RecursiveRenaming.plan ρ p) (indexed ρ f), ?_, requests_hold ρ hh⟩
  simp only [InductiveGeneratedCertificates.equationRequests, families, constructor_index,
    List.getElem?_map, hf, Option.map_some, Option.bind_some, equation_plan ρ hp,
    prefix_domains, ← DependentRenaming.context, List.length_map]

end VibeMath.Research.InductiveRenaming
