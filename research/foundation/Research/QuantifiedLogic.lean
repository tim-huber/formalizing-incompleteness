import Research.ContextualLogic

/-! Quantifier combinators for arbitrary core predicates with number parameters. -/

open Lean4Lean

namespace VibeMath.Research.QuantifiedLogic

open LeanSyntax LeanTyping PropositionalRules ContextualLogic ExistentialRules

/-- Universally quantify the newest natural-number variable in a core formula body. -/
def all (body : VExpr) : VExpr := .forallE natType body
/-- Existentially quantify the newest natural-number variable by abstracting the body into a
predicate. -/
def ex (body : VExpr) : VExpr := existsApp (.lam natType body)
/-- Insert a variable immediately after the newest binder: preserve index zero and shift every
higher index by one. -/
def insert (body : VExpr) : VExpr := body.liftN 1 1

@[simp] theorem lift_all (body : VExpr) : (all body).lift = all (insert body) := rfl
@[simp] theorem lift_ex (body : VExpr) : (ex body).lift = ex (insert body) := rfl
@[simp] theorem insert_not (body : VExpr) : insert (notExpr body) = notExpr (insert body) := rfl
@[simp] theorem insert_binary (name : Lean.Name) (p q : VExpr) :
    insert (binary name p q) = binary name (insert p) (insert q) := rfl
@[simp] theorem insert_lift (p : VExpr) : insert p.lift = p.lift.lift := by
  simp [insert, VExpr.liftN'_liftN_lo, VExpr.liftN_liftN]
@[simp] theorem insert_arrow (p q : VExpr) :
    insert (arrow p q) = arrow (insert p) (insert q) := by
  simp [insert, arrow, VExpr.liftN, ← VExpr.liftN'_comm (h := Nat.zero_le 1)]

variable {env : VEnv} {Γ : List VExpr} {p q : VExpr}

theorem body_weak (ordered : env.Ordered) (extra : VExpr)
    (hp : env.HasType 0 (natType :: Γ) p propType) :
    env.HasType 0 (natType :: extra :: Γ) (insert p) propType :=
  hp.weakN ordered (Ctx.LiftN.succ Ctx.LiftN.one)

theorem derivation_weak (ordered : env.Ordered) (extra : VExpr)
    (h : Derives env (natType :: Γ) p) :
    Derives env (natType :: extra :: Γ) (insert p) := by
  obtain ⟨proof, hproof⟩ := h
  exact ⟨insert proof, hproof.weakN ordered (Ctx.LiftN.succ Ctx.LiftN.one)⟩

theorem all_typed (A : LeanTyping.Signature env)
    (hp : env.HasType 0 (natType :: Γ) p propType) :
    env.HasType 0 Γ (all p) propType := by
  have h := VEnv.IsDefEq.forallEDF (A.nat_typed Γ) hp
  have levels : env.IsDefEq 0 Γ (.sort (.imax (.succ .zero) .zero)) propType
      (.sort (.succ (.imax (.succ .zero) .zero))) :=
    .sortDF ⟨trivial, trivial⟩ trivial VLevel.imax_zero
  exact .defeqDF levels h

theorem ex_typed (A : LeanTyping.Signature env)
    (hp : env.HasType 0 (natType :: Γ) p propType) :
    env.HasType 0 Γ (ex p) propType := by
  have hc : env.HasType 0 Γ (.const ``Exists [.succ .zero])
      (existsType.instL [.succ .zero]) :=
    .constDF A.existsConst (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  have hc' : env.HasType 0 Γ (.app (.const ``Exists [.succ .zero]) natType)
      (.forallE (.forallE natType propType) propType) := by
    simpa [VEnv.HasType, existsType, propType, natType,
      VExpr.instL, VLevel.inst, VExpr.inst, VExpr.instVar, VExpr.liftN] using
      VEnv.IsDefEq.appDF hc (A.nat_typed Γ)
  exact .appDF hc' (.lamDF (A.nat_typed Γ) hp)

theorem all_intro (A : LeanTyping.Signature env)
    (h : Derives env (natType :: Γ) p) : Derives env Γ (all p) := by
  obtain ⟨proof, hproof⟩ := h
  exact ⟨.lam natType proof, .lamDF (A.nat_typed Γ) hproof⟩

theorem predicate_at_fresh (ordered : env.Ordered)
    (hp : env.HasType 0 (natType :: Γ) p propType) :
    env.IsDefEq 0 (natType :: Γ)
      (.app (VExpr.lam natType p).lift (.bvar 0)) p propType := by
  have witness : env.HasType 0 (natType :: Γ) (.bvar 0) natType := .bvar .zero
  have hb := VEnv.IsDefEq.beta (body_weak ordered natType hp) witness
  simpa [VExpr.liftN, insert, VExpr.inst_liftN_bvar, propType, VExpr.inst] using hb

theorem all_elim_fresh (h : Derives env (natType :: Γ) (all p).lift) :
    Derives env (natType :: Γ) p := by
  obtain ⟨proof, hproof⟩ := h
  have witness : env.HasType 0 (natType :: Γ) (.bvar 0) natType := .bvar .zero
  refine ⟨.app proof (.bvar 0), ?_⟩
  simpa [VEnv.HasType, all, VExpr.liftN, VExpr.inst_liftN_bvar] using
    VEnv.IsDefEq.appDF hproof witness

/-- Pointwise implication gives implication between universal quantifications. -/
theorem all_map (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (hp : env.HasType 0 (natType :: Γ) p propType)
    (h : Derives env (natType :: Γ) (arrow p q)) :
    Derives env Γ (arrow (all p) (all q)) := by
  apply Derives.imp_intro (all_typed A hp)
  simp only [lift_all]
  apply all_intro A
  have h' : Derives env (natType :: all p :: Γ) (arrow (insert p) (insert q)) := by
    simpa using derivation_weak ordered (all p) h
  have major : Derives env (natType :: all p :: Γ) (all (insert p)).lift := by
    simpa using (Derives.hyp (env := env) (Γ := Γ) (p := all p)).weak ordered natType
  exact h'.imp_elim (all_elim_fresh major)

theorem ex_elim (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (elimType : env.constants ``Exists.elim = some ⟨1, existsElimType⟩)
    (hp : env.HasType 0 (natType :: Γ) p propType)
    (hq : env.HasType 0 Γ q propType)
    (major : Derives env Γ (ex p))
    (branch : Derives env Γ (all (arrow p q.lift))) : Derives env Γ q := by
  have applied := predicate_at_fresh ordered hp
  have qtyped : env.HasType 0
      (.app (VExpr.lam natType p).lift (.bvar 0) :: natType :: Γ)
      q.lift.lift propType := (hq.weak ordered).weak ordered
  have equality := VEnv.IsDefEq.forallEDF (A.nat_typed Γ)
    (VEnv.IsDefEq.forallEDF applied qtyped)
  have equality' : env.IsDefEq 0 Γ (branchType (.lam natType p) q)
      (all (arrow p q.lift)) (.sort (.imax (.succ .zero) (.imax .zero .zero))) := by
    simpa [branchType, all, arrow, VExpr.liftN_liftN] using equality
  obtain ⟨proof, hproof⟩ := major
  obtain ⟨branch, hbranch⟩ := branch
  exact ⟨_, exists_elim_core A elimType (.lamDF (A.nat_typed Γ) hp) hq hproof
    (.defeqDF (.symm equality') hbranch)⟩

/-- The freshly bound number can witness the existential. The conclusion is
lifted because the existential lives outside that number's binder. -/
theorem witness_implication (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    (hp : env.HasType 0 (natType :: Γ) p propType) :
    Derives env (natType :: Γ) (arrow p (ex p).lift) := by
  have predicate : env.HasType 0 Γ (.lam natType p) (.forallE natType propType) :=
    .lamDF (A.nat_typed Γ) hp
  have applied := predicate_at_fresh ordered hp
  apply Derives.imp_intro hp
  have predicate' : env.HasType 0 (p :: natType :: Γ)
      (VExpr.lam natType p).lift.lift (.forallE natType propType) :=
    (predicate.weak ordered).weak ordered
  have witness : env.HasType 0 (p :: natType :: Γ) (.bvar 1) natType :=
    .bvar (.succ .zero)
  have instanceProof : env.HasType 0 (p :: natType :: Γ) (.bvar 0)
      (.app (VExpr.lam natType p).lift.lift (.bvar 1)) :=
    .defeqDF (.symm (applied.weak ordered)) (.bvar .zero)
  exact ⟨_, exists_intro_core A introType predicate' witness instanceProof⟩

theorem witness_general (ordered : env.Ordered) (A : LeanTyping.Signature env)
    (introType : env.constants ``Exists.intro = some ⟨1, existsIntroType⟩)
    {t : VExpr} (hp : env.HasType 0 (natType :: Γ) p propType)
    (ht : env.HasType 0 Γ t natType)
    (hi : env.HasType 0 Γ (p.inst t) propType) :
    Derives env Γ (arrow (p.inst t) (ex p)) := by
  have predicate : env.HasType 0 Γ (.lam natType p) (.forallE natType propType) :=
    .lamDF (A.nat_typed Γ) hp
  have applied : env.IsDefEq 0 Γ (.app (.lam natType p) t) (p.inst t) propType :=
    .beta hp ht
  apply Derives.imp_intro hi
  have instanceProof : env.HasType 0 (p.inst t :: Γ) (.bvar 0)
      (.app (VExpr.lam natType p).lift t.lift) :=
    .defeqDF (.symm (applied.weak ordered)) (.bvar .zero)
  exact ⟨_, exists_intro_core A introType (predicate.weak ordered) (ht.weak ordered)
    instanceProof⟩

end VibeMath.Research.QuantifiedLogic
