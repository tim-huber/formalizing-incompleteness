import Research.EqualityRules

/-! Equality congruence for arbitrary core terms and binary arithmetic symbols. -/

open Lean4Lean

namespace VibeMath.Research.EqualityCongruence

open LeanSyntax LeanTyping PropositionalRules ContextualLogic EqualityRules

variable {env : VEnv} (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    (reflType : env.constants ``Eq.refl = some ⟨1, eqReflType⟩)
    {Γ : List VExpr}

include ordered A ndrec reflType in
theorem term_congruence {body a b : VExpr}
    (ht : env.HasType 0 (natType :: Γ) body natType)
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (he : Derives env Γ (natEq a b)) :
    Derives env Γ (natEq (body.inst a) (body.inst b)) := by
  have hβ : env.IsDefEq 0 Γ (.app (.lam natType body) a) (body.inst a) natType := .beta ht ha
  have hta : env.HasType 0 Γ (body.inst a) natType := .trans (.symm hβ) hβ
  have hp : env.HasType 0 (natType :: Γ) (natEq (body.inst a).lift body) propType :=
    nat_eq_typed A (hta.weak ordered) ht
  have hpa : Derives env Γ ((natEq (body.inst a).lift body).inst a) := by
    simpa [natEq, eqApp, natType, VExpr.inst, VExpr.inst_lift] using reflexivity A reflType hta
  simpa [natEq, eqApp, natType, VExpr.inst, VExpr.inst_lift] using
    transport_predicate A ndrec hp ha hb hpa he

include ordered A ndrec reflType in
theorem binary_congruence {f a b c d : VExpr}
    (hf : env.HasType 0 Γ f binaryNat)
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (hc : env.HasType 0 Γ c natType) (hd : env.HasType 0 Γ d natType)
    (hab : Derives env Γ (natEq a b)) (hcd : Derives env Γ (natEq c d)) :
    Derives env Γ (natEq (.app (.app f a) c) (.app (.app f b) d)) := by
  have hf' : env.HasType 0 (natType :: Γ) f.lift binaryNat := hf.weak ordered
  have hbody₁ : env.HasType 0 (natType :: Γ) (.app (.app f.lift (.bvar 0)) c.lift) natType :=
    .appDF (.appDF hf' (.bvar .zero)) (hc.weak ordered)
  have hbody₂ : env.HasType 0 (natType :: Γ) (.app (.app f.lift b.lift) (.bvar 0)) natType :=
    .appDF (.appDF hf' (hb.weak ordered)) (.bvar .zero)
  have h₁ : Derives env Γ (natEq (.app (.app f a) c) (.app (.app f b) c)) := by
    simpa [VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
      term_congruence ordered A ndrec reflType hbody₁ ha hb hab
  have h₂ : Derives env Γ (natEq (.app (.app f b) c) (.app (.app f b) d)) := by
    simpa [VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
      term_congruence ordered A ndrec reflType hbody₂ hc hd hcd
  exact transitivity A ordered ndrec (.appDF (.appDF hf ha) hc)
    (.appDF (.appDF hf hb) hc) (.appDF (.appDF hf hb) hd) h₁ h₂

include ordered A ndrec in
theorem relation_congruence {r a b c d : VExpr}
    (hr : env.HasType 0 Γ r binaryRelation)
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (hc : env.HasType 0 Γ c natType) (hd : env.HasType 0 Γ d natType)
    (hab : Derives env Γ (natEq a b)) (hcd : Derives env Γ (natEq c d))
    (hrel : Derives env Γ (.app (.app r a) c)) :
    Derives env Γ (.app (.app r b) d) := by
  have hr' : env.HasType 0 (natType :: Γ) r.lift binaryRelation := hr.weak ordered
  have hp₁ : env.HasType 0 (natType :: Γ) (.app (.app r.lift (.bvar 0)) c.lift) propType :=
    .appDF (.appDF hr' (.bvar .zero)) (hc.weak ordered)
  have hp₂ : env.HasType 0 (natType :: Γ) (.app (.app r.lift b.lift) (.bvar 0)) propType :=
    .appDF (.appDF hr' (hb.weak ordered)) (.bvar .zero)
  have hrel' : Derives env Γ ((VExpr.app (.app r.lift (.bvar 0)) c.lift).inst a) := by
    simpa [VExpr.inst, VExpr.instVar, VExpr.inst_lift] using hrel
  have hmid : Derives env Γ ((VExpr.app (.app r.lift b.lift) (.bvar 0)).inst c) := by
    simpa [VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
      transport_predicate A ndrec hp₁ ha hb hrel' hab
  simpa [VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
    transport_predicate A ndrec hp₂ hc hd hmid hcd

end VibeMath.Research.EqualityCongruence
