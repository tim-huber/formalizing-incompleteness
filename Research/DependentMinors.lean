import Research.RecursiveArguments

/-! General minor-premise and computation-body construction.
Dependent constructor fields are bound first. Pointwise recursive hypotheses
are then appended, in the native recursor convention. The generated right side
passes the actual recursive-call terms to the selected minor premise.
This is a typing theorem for the generator, not a general declaration-admission rule.
-/

open Lean4Lean

namespace VibeMath.Research.DependentMinors

open DependentTelescope DependentArguments RecursiveArguments GeneratedEquations

/-- Append hypotheses all expressed in the same constructor-field context.
Their binders do not occur in later hypotheses or in the result. -/
def hypotheses : List VExpr → VExpr → VExpr
  | [], result => result
  | H :: rest, result => .forallE H (hypotheses rest result).lift

theorem hypotheses_typed {env : VEnv} {U : Nat} {Γ : List VExpr} {result : VExpr}
    (henv : env.Ordered) (types : List VExpr) (ht : ∀ H ∈ types, env.IsType U Γ H)
    (hr : env.IsType U Γ result) : env.IsType U Γ (hypotheses types result) := by
  induction types with
  | nil => exact hr
  | cons H rest ih =>
    obtain ⟨u, hh⟩ := ht H (List.mem_cons_self ..)
    obtain ⟨v, htail⟩ := ih (fun T hT => ht T (List.mem_cons_of_mem _ hT))
    exact ⟨_, VEnv.HasType.forallE hh (htail.weakN henv .one)⟩

/-- Supply each actual recursive-call result to its corresponding generated hypothesis. -/
theorem apply_hypotheses {env : VEnv} {U : Nat} {Γ : List VExpr}
    {types values : List VExpr} {branch result : VExpr}
    (hv : List.Forall₂ (fun value type => env.HasType U Γ value type) values types)
    (hb : env.HasType U Γ branch (hypotheses types result)) :
    env.HasType U Γ (DependentArguments.apply branch values) result := by
  induction hv generalizing branch with
  | nil => exact hb
  | cons head tail ih =>
    have applied := VEnv.HasType.app hb head
    rw [VExpr.inst_lift] at applied
    exact ih applied

/-- One recursive field, with its selected family interface in the final field context.
Different entries may select different families in a mutual block. -/
structure Call where
  /-- Function domains and indices of this recursive field. -/
  argument : Argument
  /-- The selected indexed family, already applied to shared parameters. -/
  family : VExpr
  /-- The corresponding motive. -/
  motive : VExpr
  /-- The corresponding recursor after parameters, motives, and minor premises. -/
  recursor : VExpr
  /-- The recursive constructor field in the final constructor context. -/
  field : VExpr

/-- The pointwise induction hypothesis generated from this recursive field. -/
def Call.hypothesis (c : Call) : VExpr := c.argument.hypothesis c.motive c.field

/-- The complete pointwise recursive-call term passed to the selected branch. -/
def Call.value (c : Call) : VExpr := c.argument.recursiveCall c.recursor c.field

/-- The indexed motive and recursive field suffice to type the hypothesis.
No recursor is required while generating the recursor's own header. -/
structure Call.MotiveTyped (env : VEnv) (U : Nat) (Γ : List VExpr) (c : Call) : Prop where
  /-- Indexed motive data and the actual field's typing. -/
  interface : ∃ indexDomains v,
    WellFormed env U Γ c.argument.domains ∧
    DependentArguments.Typed env U (context Γ c.argument.domains)
      (DependentTelescope.lift c.argument.domains.length 0 indexDomains) c.argument.indices ∧
    env.HasType U Γ c.motive (motiveType indexDomains c.family v) ∧
    env.HasType U Γ c.field (c.argument.type c.family)

theorem Call.MotiveTyped.hypothesis {env : VEnv} {U : Nat} {Γ : List VExpr} {c : Call}
    (h : c.MotiveTyped env U Γ) (henv : env.Ordered) : env.IsType U Γ c.hypothesis := by
  obtain ⟨indices, v, hw, hi, hm, hf⟩ := h.interface
  exact c.argument.hypothesis_typed henv hw hi hm hf

/-- Ordinary typing obligations for the selected indexed interface and recursive field.
No typing derivation for the generated hypothesis or recursive-call term is a premise. -/
structure Call.Typed (env : VEnv) (U : Nat) (Γ : List VExpr) (c : Call) : Prop where
  /-- The indexed interface supplies a telescope and motive universe. -/
  interface : ∃ indexDomains v,
    WellFormed env U Γ c.argument.domains ∧
    DependentArguments.Typed env U (context Γ c.argument.domains)
      (DependentTelescope.lift c.argument.domains.length 0 indexDomains) c.argument.indices ∧
    env.HasType U Γ c.motive (motiveType indexDomains c.family v) ∧
    env.HasType U Γ c.recursor (recursorType indexDomains c.family c.motive) ∧
    env.HasType U Γ c.field (c.argument.type c.family)

theorem Call.Typed.motiveTyped {env : VEnv} {U : Nat} {Γ : List VExpr} {c : Call}
    (h : c.Typed env U Γ) : c.MotiveTyped env U Γ := by
  obtain ⟨indices, v, hw, hi, hm, _, hf⟩ := h.interface
  exact ⟨indices, v, hw, hi, hm, hf⟩

theorem Call.Typed.hypothesis {env : VEnv} {U : Nat} {Γ : List VExpr} {c : Call}
    (h : c.Typed env U Γ) (henv : env.Ordered) : env.IsType U Γ c.hypothesis :=
  h.motiveTyped.hypothesis henv

theorem Call.Typed.value {env : VEnv} {U : Nat} {Γ : List VExpr} {c : Call}
    (h : c.Typed env U Γ) (henv : env.Ordered) : env.HasType U Γ c.value c.hypothesis := by
  obtain ⟨indices, v, hw, hi, _, hr, hf⟩ := h.interface
  exact c.argument.recursiveCall_typed henv hw hi hr hf

theorem calls_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (calls : List Call) (hc : ∀ c ∈ calls, c.Typed env U Γ) :
    List.Forall₂ (fun value type => env.HasType U Γ value type)
      (calls.map Call.value) (calls.map Call.hypothesis) := by
  induction calls with
  | nil => exact .nil
  | cons c cs ih =>
    exact .cons ((hc c (List.mem_cons_self ..)).value henv)
      (ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)))

/-- A constructor's dependent fields, output indices, and ordered recursive calls.
All output-index and call expressions are interpreted after every field is bound.
A declaration generator must also prove this plan covers its actual recursive fields. -/
structure Plan where
  /-- The complete dependent constructor-field telescope. -/
  domains : List VExpr
  /-- The constructor's result indices, which may depend on its fields. -/
  resultIndices : List VExpr
  /-- Calls are ordered by the recursive fields in the constructor. -/
  calls : List Call

/-- The constructor's indexed result family after binding all fields. -/
def Plan.familyAt (p : Plan) (family : VExpr) : VExpr :=
  DependentArguments.apply (family.liftN p.domains.length) p.resultIndices

/-- The constructor type includes all dependent fields and their exact result indices. -/
def Plan.constructorType (p : Plan) (family : VExpr) : VExpr := foralls p.domains (p.familyAt family)

/-- The branch result is the motive at the constructor's indices and complete application. -/
def Plan.result (p : Plan) (motive ctor : VExpr) : VExpr :=
  .app (p.familyAt motive) (applyFresh p.domains ctor)

/-- Bind every constructor field, then every generated recursive hypothesis. -/
def Plan.minorType (p : Plan) (motive ctor : VExpr) : VExpr :=
  foralls p.domains (hypotheses (p.calls.map Call.hypothesis) (p.result motive ctor))

/-- Generate the complete field-bound equation from the constructor and its selected branch. -/
def Plan.equation (p : Plan) (motive ctor branch rec : VExpr) : Body :=
  ⟨lambdas p.domains (.app (p.familyAt rec) (applyFresh p.domains ctor)),
    lambdas p.domains
      (DependentArguments.apply (applyFresh p.domains branch) (p.calls.map Call.value)),
    foralls p.domains (p.result motive ctor)⟩

variable {env : VEnv} {U : Nat} {Γ indexDomains : List VExpr} {family motive ctor branch rec : VExpr}
  {v : VLevel}

/-- Arbitrary dependent fields and indexed recursive hypotheses form a typed minor premise. -/
theorem Plan.minorType_typed (p : Plan) (henv : env.Ordered)
    (hw : WellFormed env U Γ p.domains)
    (hi : Typed env U (context Γ p.domains)
      (DependentTelescope.lift p.domains.length 0 indexDomains) p.resultIndices)
    (hm : env.HasType U Γ motive (motiveType indexDomains family v))
    (hc : env.HasType U Γ ctor (p.constructorType family))
    (hcall : ∀ c ∈ p.calls, c.MotiveTyped env U (context Γ p.domains)) :
    env.IsType U Γ (p.minorType motive ctor) := by
  apply foralls_typed hw
  apply hypotheses_typed henv
  · intro H hH
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hH
    exact (hcall c hmem).hypothesis henv
  · exact ⟨v, VEnv.HasType.app (motive_at hi (weaken_motive henv hm p.domains))
      (applyFresh_typed henv hc)⟩

/-- Both generated computation sides are typed for arbitrary dependent indices and
function-valued recursive fields, including calls to different mutually declared families. -/
theorem Plan.equation_typed (p : Plan) (henv : env.Ordered)
    (hw : WellFormed env U Γ p.domains)
    (hi : Typed env U (context Γ p.domains)
      (DependentTelescope.lift p.domains.length 0 indexDomains) p.resultIndices)
    (hc : env.HasType U Γ ctor (p.constructorType family))
    (hb : env.HasType U Γ branch (p.minorType motive ctor))
    (hr : env.HasType U Γ rec (recursorType indexDomains family motive))
    (hcall : ∀ c ∈ p.calls, c.Typed env U (context Γ p.domains)) :
    (p.equation motive ctor branch rec).Typed env U Γ := by
  constructor
  · exact lambdas_typed hw (fiber_apply (recursor_at hi (weaken_recursor henv hr p.domains))
      (applyFresh_typed henv hc))
  · apply lambdas_typed hw
    exact apply_hypotheses (calls_typed henv p.calls hcall) (applyFresh_typed henv hb)

end VibeMath.Research.DependentMinors
