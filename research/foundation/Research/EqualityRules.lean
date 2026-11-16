import Research.InductionAxiom

/-!
Core proof terms for equality on Nat, using the exact universe-polymorphic
signature of Eq.ndrec. These finite lookup assumptions must eventually be
supplied by the admitted standard environment.
-/

open Lean4Lean

namespace VibeMath.Research.EqualityRules

open LeanSyntax LeanTyping PropositionalRules ContextualLogic
open Induction (zeroExpr succExpr)

/-- Apply universe-polymorphic core equality to a type and two terms. -/
def eqApp (level : VLevel) (α a b : VExpr) : VExpr :=
  .app (.app (.app (.const ``Eq [level]) α) a) b

/-- Core equality specialized to natural numbers. -/
def natEq (a b : VExpr) : VExpr := eqApp (.succ .zero) natType a b

/-- The exact universe-polymorphic header of reflexivity: every term equals itself. -/
def eqReflType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0)
    (eqApp (.param 0) (.bvar 1) (.bvar 0) (.bvar 0)))

/-- The dependent equality-elimination header, with result universe first and domain universe
second. -/
def eqNdrecType : VExpr :=
  .forallE (.sort (.param 1))
    (.forallE (.bvar 0)
      (.forallE (.forallE (.bvar 1) (.sort (.param 0)))
        (.forallE (.app (.bvar 0) (.bvar 1))
          (.forallE (.bvar 3)
            (.forallE (eqApp (.param 1) (.bvar 4) (.bvar 3) (.bvar 0))
              (.app (.bvar 3) (.bvar 1)))))))

/-- The arithmetic header asserting `n + 1 = Nat.succ n` for every natural number. -/
def addOneType : VExpr :=
  .forallE natType (natEq (binary ``Nat.add (.bvar 0) (.app succExpr zeroExpr))
    (.app succExpr (.bvar 0)))

variable {env : VEnv} (A : LeanTyping.Signature env) {Γ : List VExpr}

include A in
theorem nat_eq_typed {a b : VExpr}
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType) :
    env.HasType 0 Γ (natEq a b) propType := by
  have hc : env.HasType 0 Γ (.const ``Eq [.succ .zero])
      (eqType.instL [.succ .zero]) :=
    .constDF A.eq (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have hα : env.HasType 0 Γ (.app (.const ``Eq [.succ .zero]) natType)
      binaryRelation := by
    simpa [VEnv.HasType, eqType, binaryRelation, natType, propType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN] using
      VEnv.IsDefEq.appDF hc (A.nat_typed Γ)
  exact .appDF (.appDF hα ha) hb

include A in
theorem transport
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    {motive a b proof equality : VExpr}
    (hm : env.HasType 0 Γ motive (.forallE natType propType))
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (hp : env.HasType 0 Γ proof (.app motive a))
    (he : env.HasType 0 Γ equality (natEq a b)) :
    env.HasType 0 Γ
      (.app (.app (.app (.app (.app (.app (.const ``Eq.ndrec [.zero, .succ .zero])
        natType) a) motive) proof) b) equality) (.app motive b) := by
  have hc : env.HasType 0 Γ (.const ``Eq.ndrec [.zero, .succ .zero])
      (eqNdrecType.instL [.zero, .succ .zero]) :=
    .constDF ndrec (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl
      (.cons rfl (.cons rfl .nil))
  have hα := VEnv.IsDefEq.appDF hc (A.nat_typed Γ)
  have hα' : env.HasType 0 Γ (.app (.const ``Eq.ndrec [.zero, .succ .zero]) natType)
      (.forallE natType (.forallE (.forallE natType propType)
        (.forallE (.app (.bvar 0) (.bvar 1))
          (.forallE natType (.forallE (natEq (.bvar 3) (.bvar 0))
            (.app (.bvar 3) (.bvar 1))))))) := by
    simpa [VEnv.HasType, eqNdrecType, eqApp, natEq, natType, propType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN, liftVar] using hα
  have ha' := VEnv.IsDefEq.appDF hα' ha
  have ha'' : env.HasType 0 Γ
      (.app (.app (.const ``Eq.ndrec [.zero, .succ .zero]) natType) a)
      (.forallE (.forallE natType propType) (.forallE (.app (.bvar 0) a.lift)
        (.forallE natType (.forallE (natEq (a.liftN 3) (.bvar 0))
          (.app (.bvar 3) (.bvar 1)))))) := by
    simpa [VEnv.HasType, natEq, eqApp, natType, propType,
      VExpr.inst, VExpr.instVar, VExpr.liftN, liftVar] using ha'
  have hm' := VEnv.IsDefEq.appDF ha'' hm
  have hm'' : env.HasType 0 Γ
      (.app (.app (.app (.const ``Eq.ndrec [.zero, .succ .zero]) natType) a) motive)
      (.forallE (.app motive a) (.forallE natType
        (.forallE (natEq (a.liftN 2) (.bvar 0)) (.app (motive.liftN 3) (.bvar 1))))) := by
    simpa [VEnv.HasType, natEq, eqApp, natType, propType, VExpr.inst, VExpr.instVar,
      VExpr.inst_liftN_lo, VExpr.liftN, liftVar] using hm'
  have hp' := VEnv.IsDefEq.appDF hm'' hp
  have hp'' : env.HasType 0 Γ
      (.app (.app (.app (.app (.const ``Eq.ndrec [.zero, .succ .zero]) natType) a) motive) proof)
      (.forallE natType (.forallE (natEq a.lift (.bvar 0))
        (.app (motive.liftN 2) (.bvar 1)))) := by
    simpa [VEnv.HasType, natEq, eqApp, natType, VExpr.inst, VExpr.instVar,
      VExpr.inst_liftN_lo, VExpr.liftN, liftVar] using hp'
  have hb' := VEnv.IsDefEq.appDF hp'' hb
  have hb'' : env.HasType 0 Γ
      (.app (.app (.app (.app (.app (.const ``Eq.ndrec [.zero, .succ .zero]) natType) a) motive) proof) b)
      (.forallE (natEq a b) (.app motive.lift b.lift)) := by
    simpa [VEnv.HasType, natEq, eqApp, natType, VExpr.inst, VExpr.instVar,
      VExpr.inst_liftN_lo, VExpr.liftN, liftVar] using hb'
  simpa [VEnv.HasType, VExpr.inst, VExpr.inst_lift] using VEnv.IsDefEq.appDF hb'' he

theorem add_one
    (addOne : env.constants ``Nat.add_one = some ⟨0, addOneType⟩)
    {t : VExpr} (ht : env.HasType 0 Γ t natType) :
    env.HasType 0 Γ (.app (.const ``Nat.add_one []) t)
      (natEq (binary ``Nat.add t (.app succExpr zeroExpr)) (.app succExpr t)) := by
  have hc : env.HasType 0 Γ (.const ``Nat.add_one []) addOneType :=
    .constDF addOne (by simp) (by simp) rfl .nil
  simpa [VEnv.HasType, addOneType, natEq, eqApp, binary, natType,
    succExpr, zeroExpr, VExpr.inst, VExpr.instVar] using VEnv.IsDefEq.appDF hc ht

include A in
theorem add_one_typed {t : VExpr} (ht : env.HasType 0 Γ t natType) :
    env.HasType 0 Γ (binary ``Nat.add t (.app succExpr zeroExpr)) natType := by
  have hc : env.HasType 0 Γ (.const ``Nat.add []) binaryNat :=
    .constDF A.add (by simp) (by simp) rfl .nil
  exact .appDF (.appDF hc ht)
    (InductionAxiom.succ_typed A (InductionAxiom.zero_typed A))

include A in
theorem transport_implication (ordered : env.Ordered)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    {motive a b : VExpr}
    (hm : env.HasType 0 Γ motive (.forallE natType propType))
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (he : Derives env Γ (natEq a b)) :
    Derives env Γ (arrow (.app motive a) (.app motive b)) := by
  obtain ⟨e, he⟩ := he
  apply Derives.imp_intro (InductionAxiom.apply_typed hm ha)
  have he' : env.HasType 0 (.app motive a :: Γ) e.lift (natEq a.lift b.lift) :=
    he.weak ordered
  exact ⟨_, transport A ndrec (InductionAxiom.motive_weak ordered _ hm)
    (ha.weak ordered) (hb.weak ordered) (.bvar .zero) he'⟩

include A in
theorem reflexivity
    (reflType : env.constants ``Eq.refl = some ⟨1, eqReflType⟩)
    {a : VExpr} (ha : env.HasType 0 Γ a natType) :
    Derives env Γ (natEq a a) := by
  have hc : env.HasType 0 Γ (.const ``Eq.refl [.succ .zero])
      (eqReflType.instL [.succ .zero]) :=
    .constDF reflType (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have hα : env.HasType 0 Γ (.app (.const ``Eq.refl [.succ .zero]) natType)
      (.forallE natType (natEq (.bvar 0) (.bvar 0))) := by
    simpa [VEnv.HasType, eqReflType, eqApp, natEq, natType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN, liftVar] using
      VEnv.IsDefEq.appDF hc (A.nat_typed Γ)
  refine ⟨.app (.app (.const ``Eq.refl [.succ .zero]) natType) a, ?_⟩
  simpa [VEnv.HasType, natEq, eqApp, natType, VExpr.inst, VExpr.instVar] using
    VEnv.IsDefEq.appDF hα ha

include A in
/-- Equality substitution for any core predicate, including predicates with parameters. -/
theorem transport_predicate
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    {p a b : VExpr} (hp : env.HasType 0 (natType :: Γ) p propType)
    (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (hpa : Derives env Γ (p.inst a)) (he : Derives env Γ (natEq a b)) :
    Derives env Γ (p.inst b) := by
  obtain ⟨proof, hproof⟩ := hpa
  obtain ⟨eq, heq⟩ := he
  have hm : env.HasType 0 Γ (.lam natType p) (.forallE natType propType) :=
    .lamDF (A.nat_typed Γ) hp
  have heqa : env.IsDefEq 0 Γ (.app (.lam natType p) a) (p.inst a) propType := .beta hp ha
  have heqb : env.IsDefEq 0 Γ (.app (.lam natType p) b) (p.inst b) propType := .beta hp hb
  exact ⟨_, .defeqDF heqb (transport A ndrec hm ha hb (.defeqDF (.symm heqa) hproof) heq)⟩

include A in
theorem symmetry (ordered : env.Ordered)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    (reflType : env.constants ``Eq.refl = some ⟨1, eqReflType⟩)
    {a b : VExpr} (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (he : Derives env Γ (natEq a b)) : Derives env Γ (natEq b a) := by
  have hp : env.HasType 0 (natType :: Γ) (natEq (.bvar 0) a.lift) propType :=
    nat_eq_typed A (.bvar .zero) (ha.weak ordered)
  have hpa : Derives env Γ ((natEq (.bvar 0) a.lift).inst a) := by
    simpa [natEq, eqApp, natType, VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
      reflexivity A reflType ha
  simpa [natEq, eqApp, natType, VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
    transport_predicate A ndrec hp ha hb hpa he

include A in
theorem transitivity (ordered : env.Ordered)
    (ndrec : env.constants ``Eq.ndrec = some ⟨2, eqNdrecType⟩)
    {a b c : VExpr} (ha : env.HasType 0 Γ a natType) (hb : env.HasType 0 Γ b natType)
    (hc : env.HasType 0 Γ c natType) (hab : Derives env Γ (natEq a b))
    (hbc : Derives env Γ (natEq b c)) : Derives env Γ (natEq a c) := by
  have hp : env.HasType 0 (natType :: Γ) (natEq a.lift (.bvar 0)) propType :=
    nat_eq_typed A (ha.weak ordered) (.bvar .zero)
  have hpa : Derives env Γ ((natEq a.lift (.bvar 0)).inst b) := by
    simpa [natEq, eqApp, natType, VExpr.inst, VExpr.instVar, VExpr.inst_lift] using hab
  simpa [natEq, eqApp, natType, VExpr.inst, VExpr.instVar, VExpr.inst_lift] using
    transport_predicate A ndrec hp hb hc hpa hbc

end VibeMath.Research.EqualityRules
