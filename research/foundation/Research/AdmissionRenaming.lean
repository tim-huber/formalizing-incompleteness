import Research.WrapperRenaming
import Research.UnaryInductiveRenaming
import Research.SafeAdmission

/-!
The completed safe declaration rules are invariant under permutations fixing
the finite set of names used by the classical axiom whitelist and quotient
primitives and respecting generated recursor names. This transports actual
histories, not just individual proof terms.
-/

open Lean4Lean

namespace VibeMath.Research.AdmissionRenaming

open ConstantRenaming

variable (ρ : Equiv.Perm Lean.Name)

/-- Rename a declaration's own constant name and every constant in its type, preserving universe
parameters. -/
def constVal (ci : VConstVal) : VConstVal :=
  { name := ρ ci.name, uvars := ci.uvars, type := expr ρ ci.type }

/-- Rename a definition's header and body with the same constant-name map. -/
def defVal (ci : VDefVal) : VDefVal :=
  { toVConstVal := constVal ρ ci.toVConstVal, value := expr ρ ci.value }

/-- Rename an inductive type's header and all its constructor headers. -/
def inductiveType (ci : VInductiveType) : VInductiveType :=
  { toVConstVal := constVal ρ ci.toVConstVal, ctors := ci.ctors.map (constVal ρ) }

/-- Rename all constant references and declared names throughout a declaration; quotient admission
carries no names to transform. -/
def declaration : VDecl → VDecl
  | .axiom ci => .axiom (constVal ρ ci)
  | .def ci => .def (defVal ρ ci)
  | .opaque ci => .opaque (defVal ρ ci)
  | .example ci => .example (defVal ρ ci)
  | .quot => .quot
  | .induct d => .induct { d with types := d.types.map (inductiveType ρ) }
  | .mutualDef ds => .mutualDef (ds.map (defVal ρ))

/-- Generated recursor names must remain attached to their inductive type after
renaming. Non-inductive declarations impose no additional naming condition. -/
def RespectsRecursors : VDecl → Prop
  | .induct d => ∀ t ∈ d.types,
      ρ (.str t.name "rec") = .str (ρ t.name) "rec"
  | _ => True

@[simp] theorem wrapper_declaration (n : WrapperAdmission.Names) :
    declaration ρ (.induct (WrapperAdmission.declaration n)) =
      .induct (WrapperAdmission.declaration (n.rename ρ)) := rfl

@[simp] theorem unary_declaration (n : UnaryInductiveAdmission.Names) :
    declaration ρ (.induct (UnaryInductiveAdmission.declaration n)) =
      .induct (UnaryInductiveAdmission.declaration (n.rename ρ)) := rfl

/-- Every name that has to retain its privileged meaning under admission. -/
def protectedNames : List Lean.Name :=
  [``propext, ``Classical.choice, ``Quot.sound, ``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ++
  names DeclarationPolicy.propExtType ++ names DeclarationPolicy.choiceType ++
  names DeclarationPolicy.quotSoundType ++
  names eqConst.type ++ names quotConst.type ++ names quotMkConst.type ++
  names quotLiftConst.type ++ names quotIndConst.type ++
  names quotDefEq.lhs ++ names quotDefEq.rhs ++ names quotDefEq.type

/-- The renaming leaves every name protected by the declaration-admission policy unchanged. -/
def FixesPolicy : Prop := ∀ n ∈ protectedNames, ρ n = n

private theorem fixed_expr (h : FixesPolicy ρ) (e : VExpr)
    (he : ∀ n ∈ names e, n ∈ protectedNames) : expr ρ e = e :=
  expr_fixed ρ e (fun n hn => h n (he n hn))

private theorem fixed_constant (h : FixesPolicy ρ) (ci : VConstant)
    (he : ∀ n ∈ names ci.type, n ∈ protectedNames) : constant ρ ci = ci := by
  cases ci
  simp only [constant, fixed_expr ρ h _ he]

private theorem fixed_axiom (h : FixesPolicy ρ) {ci : VConstVal}
    (ha : DeclarationPolicy.AllowedAxiom ci) : constVal ρ ci = ci := by
  rcases ha with rfl | rfl | rfl
  · have hn := h ``propext (by decide)
    have ht := fixed_expr ρ h DeclarationPolicy.propExtType (by decide)
    simp [constVal, DeclarationPolicy.propExtAxiom, hn, ht]
  · have hn := h ``Classical.choice (by decide)
    have ht := fixed_expr ρ h DeclarationPolicy.choiceType (by decide)
    simp [constVal, DeclarationPolicy.choiceAxiom, hn, ht]
  · have hn := h ``Quot.sound (by decide)
    have ht := fixed_expr ρ h DeclarationPolicy.quotSoundType (by decide)
    simp [constVal, DeclarationPolicy.quotSoundAxiom, hn, ht]

theorem allowed (h : FixesPolicy ρ) {d : VDecl} (ha : DeclarationPolicy.Allowed d) :
    DeclarationPolicy.Allowed (declaration ρ d) := by
  cases d with
  | «axiom» ci => change DeclarationPolicy.AllowedAxiom (constVal ρ ci); rwa [fixed_axiom ρ h ha]
  | mutualDef ds => exact ha
  | «def» | «opaque» | «example» | quot | induct => trivial

@[simp] theorem toDefEq (ci : VDefVal) : (defVal ρ ci).toDefEq = equation ρ ci.toDefEq := rfl

private theorem quot_ready (h : FixesPolicy ρ) {env : VEnv} (hq : env.QuotReady) :
    (environment ρ env).QuotReady := by
  have hn := h ``Eq (by decide)
  have hc := fixed_constant ρ h eqConst (by decide)
  have he := (maps ρ env).constants hq
  simpa only [VEnv.QuotReady, hn, hc] using he

private theorem quot_add (h : FixesPolicy ρ) {env env' : VEnv} (hq : env.addQuot = some env') :
    (environment ρ env).addQuot = some (environment ρ env') := by
  have hn₁ := h ``Quot (by decide)
  have hn₂ := h ``Quot.mk (by decide)
  have hn₃ := h ``Quot.lift (by decide)
  have hn₄ := h ``Quot.ind (by decide)
  have hc₁ := fixed_constant ρ h quotConst (by decide)
  have hc₂ := fixed_constant ρ h quotMkConst (by decide)
  have hc₃ := fixed_constant ρ h quotLiftConst (by decide)
  have hc₄ := fixed_constant ρ h quotIndConst (by decide)
  have he : equation ρ quotDefEq = quotDefEq := by
    have hl := fixed_expr ρ h quotDefEq.lhs (by decide)
    have hr := fixed_expr ρ h quotDefEq.rhs (by decide)
    have ht := fixed_expr ρ h quotDefEq.type (by decide)
    simp only [equation, hl, hr, ht]
  unfold VEnv.addQuot at hq ⊢
  obtain ⟨e₁, h₁, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨e₂, h₂, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨e₃, h₃, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨e₄, h₄, hq⟩ := Option.bind_eq_some_iff.mp hq
  cases hq
  have h₁' := addConst ρ h₁
  have h₂' := addConst ρ h₂
  have h₃' := addConst ρ h₃
  have h₄' := addConst ρ h₄
  simp only [hn₁, hn₂, hn₃, hn₄, hc₁, hc₂, hc₃, hc₄] at h₁' h₂' h₃' h₄'
  rw [h₁']
  dsimp
  rw [h₂']
  dsimp
  rw [h₃']
  dsimp
  rw [h₄']
  simp [addDefEq, he]

theorem step (hf : FixesPolicy ρ) {env env' : VEnv} {d : VDecl}
    (h : SafeAdmission.Step env d env') (hr : RespectsRecursors ρ d) :
    SafeAdmission.Step (environment ρ env) (declaration ρ d) (environment ρ env') := by
  cases h with
  | admitAxiom ha ht hc =>
    apply SafeAdmission.Step.admitAxiom
    · rwa [fixed_axiom ρ hf ha]
    · exact constant_wf ρ (maps ρ _) ht
    · exact addConst ρ hc
  | definition ht hv hc =>
    rw [addDefEq]
    exact .definition (constant_wf ρ (maps ρ _) ht) (typing ρ (maps ρ _) hv) (addConst ρ hc)
  | admitOpaque ht hv hc =>
    exact .admitOpaque (constant_wf ρ (maps ρ _) ht) (typing ρ (maps ρ _) hv) (addConst ρ hc)
  | checkExample ht hv =>
    exact .checkExample (constant_wf ρ (maps ρ _) ht) (typing ρ (maps ρ _) hv)
  | quotient hready hc => exact .quotient (quot_ready ρ hf hready) (quot_add ρ hf hc)
  | wrapper ha =>
    rw [wrapper_declaration]
    apply SafeAdmission.Step.wrapper
    apply WrapperAdmission.rename_add ρ _ _ ha
    simpa [RespectsRecursors, WrapperAdmission.declaration,
      WrapperAdmission.Names.recName, WrapperAdmission.Names.rename] using hr
  | unary ha =>
    rw [unary_declaration]
    apply SafeAdmission.Step.unary
    apply UnaryInductiveAdmission.rename_add ρ _ _ ha
    simpa [RespectsRecursors, UnaryInductiveAdmission.declaration,
      UnaryInductiveAdmission.Names.recName, UnaryInductiveAdmission.Names.rename] using hr

theorem history (hf : FixesPolicy ρ) {env env' : VEnv} {ds : List VDecl}
    (h : SafeAdmission.History env ds env')
    (hr : ∀ d ∈ ds, RespectsRecursors ρ d) :
    SafeAdmission.History (environment ρ env) (ds.map (declaration ρ)) (environment ρ env') := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih =>
    exact .cons (step ρ hf hs (hr _ (List.mem_cons_self ..)))
      (ih (fun d hd => hr d (List.mem_cons_of_mem _ hd)))

end VibeMath.Research.AdmissionRenaming
