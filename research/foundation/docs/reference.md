# Technical reference

[Research overview](../README.md) · [Repository overview](../../../README.md)

This document records the constructions, module inventory, and remaining work
for the broader standard-Lean target. The fixed-core and restricted extension
deliverables are complete;
parameterized theorems below also support that larger, unfinished project.

This project builds a checked skeleton for the statement: **if a precisely
specified Lean theory is consistent, some well-typed arithmetic proposition is
neither provable nor refutable in that theory.** It reuses published Gödel–Rosser
machinery and Lean4Lean's formal typing judgment.

The project proves typing, capture-avoiding substitution, both directions of
classical negation translation, and preservation of complete first-order
derivations. It derives propositional
and quantifier rules and constructs induction proofs for arithmetic predicates
with arbitrary external number parameters. It proves every instance of Foundation’s
exact, universally closed induction schema from standard recursor and equality
lookups. It also proves that each core proof
depends on finitely many environment observations. For finite environments,
it now proves primitive-recursive numerical proof checking and recursively
enumerable derivability. This now extends to all finite histories of the
completed safe declaration rules, including the exact wrapper and recursive unary schemas, with primitive-recursive
certificates for arithmetic consequences. Global-name renaming and replay now
combine finitely many such proofs in a common extension of a prepared finite
interface. This proves deduction closure and a conditional Gödel–Rosser theorem
for all supported extensions. The specialization to Lean's standard theory is
unfinished:
`LeanTarget.Obligations` has no constructed instance for that theory. No theorem
here establishes Lean's own consistency.

## Completed first deliverables

The agreed first stopping point is complete in two senses:

1. `VibeMath.Research.peano_arithmetic_incomplete` applies the published formalization
   to prove Peano arithmetic incomplete inside Lean.
2. `ArithmeticAxiomCore.independent_arithmetic` proves conditional incompleteness
   for one fully specified finite Lean4Lean environment with explicit arithmetic
   axioms. Its only theorem argument is that environment's consistency. The
   environment, ordering, logical interface, exact computable proof certificates,
   arithmetic strength, and translation facts are all constructed, not left as
   hypotheses in the final theorem.

The second result is in [ArithmeticAxiomCore.lean](../Research/ArithmeticAxiomCore.lean).
Write `T` for its fixed environment. The conclusion is that, if `T` has no closed
proof of `False`, there is a closed arithmetic sentence whose translated
proposition has type `Prop`, with no closed proof term of either that proposition
or its negation in `T`. Provability is exactly `Lean4Lean.VEnv.HasType`, not a
replacement predicate with assumed incompleteness. This is an existence theorem;
we have not extracted a readable explicit Rosser sentence.

### Completed extension-history milestone

[ArithmeticAxiomExtensions.lean](../Research/ArithmeticAxiomExtensions.lean)
uses the identical starting environment and proves conditional incompleteness
across every finite `SafeAdmission.History`. Its only theorem argument is
`ArithmeticAxiomExtensions.Consistent`: no such history yields a closed proof of
false. This is a consistency assumption about the entire extension system,
not a consequence here of `ArithmeticAxiomCore.Consistent`.

The supported inductive branch has a closed catalog: the universe-polymorphic,
nonrecursive one-field wrapper and the recursive unary schema `T : Type`,
`zero : T`, `succ : T → T`. Each has an exact recognizer and proved effective
generation. `InductiveAdmissionChecker` classifies before insertion, so a name
collision cannot trigger fallback to a different schema. `AdmissionCertificates`
and `AdmissionHistory` retain both directions of correctness.

`GeneratedPackage` factors common insertion, freshness, replay, finite update,
and permutation proofs. These lemmas do not license arbitrary equations as
admission rules. Each schema supplies its own typing proofs and native checks.
`StructuredFreshNames` preserves derived recursor suffixes on private names.
These constructions feed amalgamation, deduction closure, and Gödel–Rosser
transfer for the enlarged supported history system.

[WrapperHistoryChecks.lean](../Research/WrapperHistoryChecks.lean) and
[UnaryInductiveHistoryChecks.lean](../Research/UnaryInductiveHistoryChecks.lean)
supply histories over the actual arithmetic base, followed by body-checked
definitions using the newly introduced types. The recursive example uses its
recursor. No native-admission or typing oracle has been added. General inductives
and consistency remain unproved.

### Exact scope of the fixed system

`ArithmeticAxiomCore.objects_eq` proves that its environment data are precisely
`extraAxioms ++ ClassicalBase.objects`; `extra_axioms_count` checks that there are
18 additional declarations. `headers` is the single production manifest;
`ConstantBatch.extend` checks freshness and well-typedness for the whole batch.
`ArithmeticAxiomCoreChecks.environment_preserved` compares the result with the
frozen pre-refactor manifest, including declaration order, and `original_endpoint`
checks the theorem against that original environment with consistency as its
only argument. They are **object-theory axioms**, encoded as finite constant data. No new host Lean `axiom` declarations are introduced. The standard
three host axioms remain the allowed dependencies of the checked metatheorem.

The first seventeen declarations have the exact translations of Foundation's
PA-minus arithmetic sentences. The following table describes their ordinary
arithmetic reading; the source definitions fix the NNF encoding exactly.

| Declaration | Arithmetic law |
| --- | --- |
| addZero | x + 0 = x |
| addAssoc | (x + y) + z = x + (y + z) |
| addComm | x + y = y + x |
| addEqOfLt | If x < y, some z < y + 1 satisfies x + z = y |
| zeroLe | Every x is zero or positive |
| zeroLtOne | 0 < 1 |
| oneLeOfZeroLt | If 0 < x, then 1 = x or 1 < x |
| addLtAdd | x < y implies x + z < y + z |
| mulZero | x * 0 = 0 |
| mulOne | x * 1 = x |
| mulAssoc | (x * y) * z = x * (y * z) |
| mulComm | x * y = y * x |
| mulLtMul | x < y and 0 < z imply x * z < y * z |
| distr | x * (y + z) = x * y + x * z |
| ltIrrefl | No x satisfies x < x |
| ltTrans | x < y and y < z imply x < z |
| ltTri | x < y, x = y, or y < x |
| Nat.add_one | x + 1 = Nat.succ x |

All free number variables in the table are universally quantified. The first
seventeen names live under `VibeMath.ObjectArithmetic`; `Nat.add_one` uses the
name and normalized type expected by the existing induction bridge. This type
is definitionally equivalent to the native header, not structurally identical.
Each declaration
has a checked proposition type and a fresh name. Equality and induction are
proved from the existing core rules. The final assembly uses IΣ₁ arithmetic
strength, though the underlying Nat recursor supplies more induction than that.

This environment is not claimed to be the whole standard Lean theory, nor are
its extra arithmetic axioms claimed to be additions allowed by `SafeAdmission`'s
standard axiom whitelist. That policy is unchanged. The theorem concerns proofs
in this fixed environment, not all later declaration histories. Consistency is
assumed, not proved; environment ordering only checks formation conditions.
Full Lean could decide the sentence independent of this system, so this result
does not by itself establish full Lean's incompleteness.

The extension theorem above separately covers later supported histories.

The remaining sections document the reusable infrastructure and the larger,
unfinished goal of connecting it to the full standard Lean theory. Deriving all
arithmetic laws from compiled native definitions and formalizing general
inductive admission are not requirements for these first two deliverables.

## Published foundations

[Saitou and Noguchi, Mechanizing Gödel's Incompleteness Theorems and Provability
Logic](https://arxiv.org/abs/2609.13780) describe the Foundation development.
We directly import its
[Gödel–Rosser theorem for recursively enumerable arithmetic theories](https://github.com/FormalizedFormalLogic/Foundation/blob/fbcfee52cb4a892087fa978366282a9ebd844f29/Foundation/FirstOrder/Incompleteness/RosserProvability.lean).
Its hypotheses are consistency, recursive enumerability of axioms, and enough
arithmetic to interpret IΣ₁. The paper points to the `v1` source release; this
project pins a later revision providing this API.

[Carneiro, Lean4Lean: Verifying a Typechecker for Lean, in Lean](https://arxiv.org/abs/2403.14064)
supplies the formal core expression datatype and typing relation used here.
Our object-level provability is literally existence of a term satisfying
`Lean4Lean.VEnv.HasType`, rather than a newly invented predicate bearing Lean's
name. Connecting a chosen environment to the intended standard Lean theory
remains necessary; connecting the formal relation to the production C++ checker
is a separate implementation question.

[Popescu and Traytel, Distilling the Requirements of Gödel's Incompleteness
Theorems with a Proof Assistant](https://doi.org/10.1007/s10817-021-09599-8)
provides a useful precedent for separating abstract hypotheses from concrete
instances. Its Isabelle code is a methodological reference, not a Lean dependency.

## What the checked code establishes

| File | Result |
| --- | --- |
| [ArithmeticAxiomCore.lean](../Research/ArithmeticAxiomCore.lean) | Completed conditional incompleteness for the concrete fixed core plus eighteen explicitly listed arithmetic axioms; consistency is the sole hypothesis. |
| [Published.lean](../Research/Published.lean) | Applies Foundation's general theorem and proves PA incomplete using Foundation's established instances. |
| [Transfer.lean](../Research/Transfer.lean) | Transfers independence from the arithmetic consequences of a target proof system to that system. Also derives recursive enumerability from exact computable proof certificates. |
| [LeanSyntax.lean](../Research/LeanSyntax.lean) | Translates all arithmetic terms and formulas to Lean4Lean expressions and proves that bound variables remain in scope. |
| [LeanTyping.lean](../Research/LeanTyping.lean) | Proves all translated sentences have type `Prop`, assuming twelve constant lookup facts. Handles equality's universe, quantifiers, and dependent variable indices. |
| [Substitution.lean](../Research/Substitution.lean) | Proves that arbitrary simultaneous substitution commutes with translation, including under nested quantifiers. Specializes this to instantiation of a bound variable. |
| [QuantifierRules.lean](../Research/QuantifierRules.lean) | Derives universal introduction, universal elimination, and their beta reduction directly in Lean4Lean's typing judgment. |
| [Induction.lean](../Research/Induction.lean) | Constructs an induction proof for every unary arithmetic predicate from base and step proofs, using the exact type of `Nat.rec`. |
| [ParameterizedInduction.lean](../Research/ParameterizedInduction.lean) | Generalizes the induction construction to predicates with arbitrary external number parameters. |
| [ExistentialRules.lean](../Research/ExistentialRules.lean) | Derives existential introduction and elimination from exact standard constant types. |
| [SourceValuations.lean](../Research/SourceValuations.lean) | Connects Foundation’s numbered free variables, fresh-variable rule, and witness substitution to the arithmetic translation. |
| [PropositionalRules.lean](../Research/PropositionalRules.lean), [ClassicalRules.lean](../Research/ClassicalRules.lean) | Derive propositional constructors, eliminators, excluded middle, and double-negation elimination in the core judgment. |
| [NegationTranslation.lean](../Research/NegationTranslation.lean) | Proves equivalence between provability of native negation and translated Foundation negation for every arithmetic formula, using checked contextual and quantified proof combinators. |
| [DerivationTranslation.lean](../Research/DerivationTranslation.lean) | Translates every rule of Foundation’s actual LK calculus, then proves deduction preservation for arbitrary arithmetic theories whose axioms have core proofs. |
| [CoreSteps.lean](../Research/CoreSteps.lean), [CoreCertificates.lean](../Research/CoreCertificates.lean) | Give finite certificates for all thirteen core rules and prove soundness and completeness. Checking is decidable given decidable environment-equation membership. |
| [FiniteCertificates.lean](../Research/FiniteCertificates.lean) | Checks certificates using finite environment data; proves that every core proof in any environment has such a certificate with matching environment observations. |
| [CertificateChecks.lean](../Research/CertificateChecks.lean) | Proves and executes positive and negative examples, including beta reduction, a missing declaration, semantic universe equality, and an out-of-scope universe. |
| [LevelCoding.lean](../Research/LevelCoding.lean), [LevelRecursion.lean](../Research/LevelRecursion.lean), [LevelComputability.lean](../Research/LevelComputability.lean) | Give an explicit numerical bijection for universe expressions and prove primitive-recursiveness of constructors, structural recursion, evaluation, substitution, and scope checking. |
| [LevelSmallModel.lean](../Research/LevelSmallModel.lean), [LevelEquivalenceComputability.lean](../Research/LevelEquivalenceComputability.lean) | Prove a finite witness bound for universe inequality, then primitive-recursiveness of semantic equality and the existing normalizer-based equality checker. |
| [LevelDecision.lean](../Research/LevelDecision.lean) | Gives an executable checker equivalent to semantic universe-level equality, using the canonical normalizer after replacing two upstream assumptions with checked proofs. Its primitive-recursiveness is proved by the finite-witness development below. |
| [FiniteSupport.lean](../Research/FiniteSupport.lean) | Replays any core proof using finitely many constant lookups and equations; locates proofs in stages of a directed covering family. |
| [DeclarationPolicy.lean](../Research/DeclarationPolicy.lean) | Permits exactly the full standard propext, Classical.choice, and Quot.sound declarations, and excludes raw mutual recursion; proves why circular declarations can otherwise introduce a proof of False. |
| [LeanTarget.lean](../Research/LeanTarget.lean) | States the actual Lean4Lean proof relation, bundles outstanding obligations, and proves the conditional endpoint from those obligations. |
| [KernelChecks.lean](../Research/KernelChecks.lean) | Compares thirty constant signatures, up to native definitional equality with running Lean; kernel-checks generated propositions and induction, existential, and double-negation proofs. |
| [NameCoding.lean](../Research/NameCoding.lean), [ExprCoding.lean](../Research/ExprCoding.lean) | Give explicit effective encodings for Unicode names and full core expressions, with exact decoding and primitive-recursive code validation. |
| [ExprRecursion.lean](../Research/ExprRecursion.lean), [ExprFold.lean](../Research/ExprFold.lean), [ExprComputability.lean](../Research/ExprComputability.lean) | Prove primitive-recursiveness of traversal under binders, lifting, universe substitution, and term substitution. |
| [RecordCoding.lean](../Research/RecordCoding.lean), [RuleCoding.lean](../Research/RuleCoding.lean), [RuleComputability.lean](../Research/RuleComputability.lean), [FiniteSideConditions.lean](../Research/FiniteSideConditions.lean) | Encode certificate records and all thirteen rules, and prove their conclusions, premises, and finite-environment side conditions primitive recursive. |
| [TraceCertificates.lean](../Research/TraceCertificates.lean), [TraceComputability.lean](../Research/TraceComputability.lean) | Flatten proof trees into exact list certificates, prove a numerical certificate predicate primitive recursive, and prove core derivability recursively enumerable for every finite environment. |
| [TranslationComputability.lean](../Research/TranslationComputability.lean), [ArithmeticCertificateInstance.lean](../Research/ArithmeticCertificateInstance.lean) | Prove the arithmetic translation primitive recursive and construct the exact `ArithmeticCertificates` value for every finite environment. The finite-environment incompleteness theorem has no remaining certificate hypothesis. |
| [ImplicationTranslation.lean](../Research/ImplicationTranslation.lean), [InductionAxiom.lean](../Research/InductionAxiom.lean) | Internalize implication conversions and the Nat induction rule as core proof terms in arbitrary contexts. |
| [EqualityRules.lean](../Research/EqualityRules.lean), [AdditionInduction.lean](../Research/AdditionInduction.lean) | Construct equality transport and convert successor induction to induction using addition by one. |
| [InductionFormula.lean](../Research/InductionFormula.lean), [UniversalClosure.lean](../Research/UniversalClosure.lean), [SourceInduction.lean](../Research/SourceInduction.lean) | Prove Foundation’s exact NNF induction schema, with arbitrary predicates and universal closure of all free parameters. |
| [ArithmeticStrength.lean](../Research/ArithmeticStrength.lean) | Derive PA and IΣ₁ strength from the finite PA-minus base; the finite-environment incompleteness endpoint no longer assumes an infinite induction family. |
| [EqualityCongruence.lean](../Research/EqualityCongruence.lean), [EqualityAxioms.lean](../Research/EqualityAxioms.lean) | Derive all of Foundation’s arithmetic equality axioms, including function and relation congruence, from `Eq.refl` and `Eq.ndrec`. |
| [PeanoMinusBase.lean](../Research/PeanoMinusBase.lean) | Reduce the remaining arithmetic proof obligation to seventeen explicit sentences; equality and induction are derived separately. |
| [NativeArithmeticChecks.lean](../Research/NativeArithmeticChecks.lean) | Kernel-check native proofs of all seventeen translated sentences. These are integration checks; formal object-environment proofs are a separate obligation, with zeroLtOne now supplied by NatOrderProofs. |
| [SafeAdmission.lean](../Research/SafeAdmission.lean), [QuotientAdmission.lean](../Research/QuotientAdmission.lean) | Specify the completed safe admission rules, including the restricted wrapper and recursive unary branches, and prove preservation of environment ordering, monotonicity, and the exact axiom policy. |
| [DeclarationCoding.lean](../Research/DeclarationCoding.lean), [FiniteAdmission.lean](../Research/FiniteAdmission.lean), [AdmissionCertificates.lean](../Research/AdmissionCertificates.lean), [AdmissionComputability.lean](../Research/AdmissionComputability.lean) | Encode declarations, implement exact finite environment updates, and prove the admission certificate checker sound, complete, and primitive recursive. |
| [AdmissionHistory.lean](../Research/AdmissionHistory.lean), [ExtensionEnumeration.lean](../Research/ExtensionEnumeration.lean), [ExtensionArithmetic.lean](../Research/ExtensionArithmetic.lean) | Thread preceding environments through certified histories and prove core derivability and arithmetic consequences recursively enumerable across all supported finite extensions. |
| [AdmissionChecks.lean](../Research/AdmissionChecks.lean) | Supply explicit proof-tree certificates admitting a closed identity definition; reject forged axiom types, raw mutual recursion, and duplicate names. Seven execution checks include the exact quotient axiom and rejection of altered quotient types/universe counts. |
| [ConstantRenaming.lean](../Research/ConstantRenaming.lean), [EnvironmentRenaming.lean](../Research/EnvironmentRenaming.lean), [AdmissionRenaming.lean](../Research/AdmissionRenaming.lean) | Transport all core inference rules and completed safe admission histories under global-name permutations that preserve the axiom and quotient policy. |
| [FreshNames.lean](../Research/FreshNames.lean), [FiniteRenaming.lean](../Research/FiniteRenaming.lean) | Move finite private namespaces away from any finite clash set, fixing the exact finite starting environment. These supply the private-name permutations used by the common-extension theorem. |
| [DeclarationReplay.lean](../Research/DeclarationReplay.lean), [HistoryAmalgamation.lean](../Research/HistoryAmalgamation.lean) | Replay body-checked declarations over larger environments and combine two histories after private renaming. The initial finite interface must contain the protected names and all names used by its stored objects. |
| [JointProofs.lean](../Research/JointProofs.lean), [ArithmeticSupport.lean](../Research/ArithmeticSupport.lean) | Place any finite family of supported proofs in one common extension; prove all arithmetic translations use only the twelve initial signature names. |
| [ExtensionBridge.lean](../Research/ExtensionBridge.lean) | Derive negation compatibility and deduction closure across all supported histories. Applies Gödel–Rosser to this extension system, reducing the remaining arithmetic premise to the existing seventeen-sentence base and standard lookups. |
| [FiniteUpdates.lean](../Research/FiniteUpdates.lean) | Share finite constant insertion and equation updates below the declaration policy. |
| [WrapperComputability.lean](../Research/WrapperComputability.lean), [WrapperRenaming.lean](../Research/WrapperRenaming.lean) | Prove primitive-recursive wrapper generation/recognition and transport of the generated package under permutations preserving its recursor name. |
| [FinitePermutation.lean](../Research/FinitePermutation.lean), [StructuredFreshNames.lean](../Research/StructuredFreshNames.lean) | Reuse Mathlib's finite-injection extension theorem to move private names together under a fresh prefix while fixing a finite interface and preserving generated suffixes. |
| [ArithmeticAxiomExtensions.lean](../Research/ArithmeticAxiomExtensions.lean), [WrapperHistoryChecks.lean](../Research/WrapperHistoryChecks.lean) | Supply every obligation for conditional incompleteness across supported histories over the fixed arithmetic base; check a wrapper followed by a definition using it. |
| [WrapperAdmission.lean](../Research/WrapperAdmission.lean), [WrapperAdmissionChecker.lean](../Research/WrapperAdmissionChecker.lean), [WrapperAdmissionChecks.lean](../Research/WrapperAdmissionChecks.lean) | Generate the one-parameter, one-field, nonrecursive wrapper schema for arbitrary names. Prove exact recognition, finite/abstract update agreement, success for distinct fresh names, ordering preservation, and monotonicity. Compare all headers and metadata with native Lean and kernel-check the generated equation. Integrated with SafeAdmission.Step, effective enumeration, and the concrete extension endpoint. |
| [GeneratedPackage.lean](../Research/GeneratedPackage.lean), [GeneratedPackageFinite.lean](../Research/GeneratedPackageFinite.lean), [GeneratedPackageComputability.lean](../Research/GeneratedPackageComputability.lean), [GeneratedPackageRenaming.lean](../Research/GeneratedPackageRenaming.lean) | Shared package insertion, freshness, replay, finite realization, primitive recursiveness, and permutation transport. No arbitrary-package admission rule is introduced. |
| [UnaryInductiveAdmission.lean](../Research/UnaryInductiveAdmission.lean), [UnaryInductiveChecker.lean](../Research/UnaryInductiveChecker.lean), [UnaryInductiveComputability.lean](../Research/UnaryInductiveComputability.lean), [UnaryInductiveRenaming.lean](../Research/UnaryInductiveRenaming.lean) | Generate and admit the exact recursive unary schema with four headers and two dependent equations; prove typing, recognition, effective updates, and transport. |
| [UnaryInductiveChecks.lean](../Research/UnaryInductiveChecks.lean), [UnaryInductiveHistoryChecks.lean](../Research/UnaryInductiveHistoryChecks.lean) | Compare native metadata, headers, and equations; connect the existing Nat package to the safe rule; certify a recursive history and reject malformed inputs and name collisions. |
| [InductiveAdmissionChecker.lean](../Research/InductiveAdmissionChecker.lean), [InductiveAdmissionComputability.lean](../Research/InductiveAdmissionComputability.lean) | Classify the closed schema catalog and prove primitive-recursive dispatch without fallback after an insertion failure. |
| [NatAdmission.lean](../Research/NatAdmission.lean), [NatAdmissionChecks.lean](../Research/NatAdmissionChecks.lean) | Construct a concrete ordered core environment containing Nat, zero, successor, Nat.rec, and both computation equations. Check its metadata, signatures, and reduction right-hand sides against native Lean. Its exact specialization is now connected to SafeAdmission.Step by UnaryInductiveChecks.nat_step; general inductive admission remains open. |
| [NativeDeclarationData.lean](../Research/NativeDeclarationData.lean), [DefinitionAdmission.lean](../Research/DefinitionAdmission.lean) | Export safe native declarations as literal data and admit them only after separate formal core proofs of their headers and bodies. Definition projections use named native functions where available, with casesOn for the projection itself. Theorem export expands projections directly through primitive recursors to avoid generated-helper cycles. Natural-number notation is lowered when it reduces to a native literal. Every expansion is checked against the native term and rejects incomplete elaboration. Opaque theorem admission checks the body but stores no unfolding equation. |
| [NatRecursorDefinitions.lean](../Research/NatRecursorDefinitions.lean) | Prove the actual native Nat.recOn and Nat.casesOn definitions admissible over the concrete Nat package. |
| [ProductAdmission.lean](../Research/ProductAdmission.lean), [ProductAdmissionChecks.lean](../Research/ProductAdmissionChecks.lean) | Construct ordered PUnit/PProd packages and compare their inductive metadata and recursor right-hand sides with native Lean. General inductive admission is still separate. |
| [BetaTyping.lean](../Research/BetaTyping.lean), [NatBelowDefinition.lean](../Research/NatBelowDefinition.lean) | Check the native Nat.below body, including beta and universe conversions, and admit its defining equation over the concrete packages. |
| [ProductDefinitions.lean](../Research/ProductDefinitions.lean) | Check and admit native PProd.casesOn, PProd.fst, and PProd.snd, using explicit beta conversions for the projections. |
| [NatRecursorReduction.lean](../Research/NatRecursorReduction.lean) | Derive zero/successor computation for arbitrary typed motives, branches, and universe levels from the stored closed Nat.rec equations, using checked beta conversion and simultaneous substitution. |
| [NatBelowReduction.lean](../Research/NatBelowReduction.lean) | Derive native Nat.below unfolding and zero/successor computation. Includes closed proofs in the constructed environment: below m 0 reduces to PUnit, and below m (succ n) to PProd (m n) (below m n). These are consequences of existing equations, not new axioms. |
| [ProductProjectionTyping.lean](../Research/ProductProjectionTyping.lean) | Instantiate the checked product projection bodies at arbitrary universes, component types, and arguments in any well-formed context; also derive typing for calls to the admitted named projection. |
| [NatBrecOnGo.lean](../Research/NatBrecOnGo.lean), [NatBrecOnDefinition.lean](../Research/NatBrecOnDefinition.lean) | Check and admit the actual native Nat.brecOn.go and Nat.brecOn bodies. The helper uses the proved Nat.below conversions for its zero and successor branches; the wrapper uses the checked product projection. |
| [NatBrecOnReduction.lean](../Research/NatBrecOnReduction.lean), [NatBrecOnChecks.lean](../Research/NatBrecOnChecks.lean) | Derive both native course-of-values computation equations from the admitted helper, primitive recursion, history conversions, and product projection. Prove the closed equations in the concrete environment and check both with the native kernel. |
| [NatBrecOnInstances.lean](../Research/NatBrecOnInstances.lean) | Instantiate both course-of-values computation rules at arbitrary universes. A concrete interface packages the proved lookup and equation facts and is preserved by checked extensions. |
| [NatCasesReduction.lean](../Research/NatCasesReduction.lean), [NatCasesInstances.lean](../Research/NatCasesInstances.lean), [NatCasesChecks.lean](../Research/NatCasesChecks.lean) | Derive both native case-analysis equations from primitive recursion, instantiate them at arbitrary universes, and check the closed equations with the native kernel. |
| [NatMatcherReduction.lean](../Research/NatMatcherReduction.lean) | Derive zero and successor computation for the shared native arithmetic matcher, with its name and result universe explicit. |
| [NatArithmeticWorkerReduction.lean](../Research/NatArithmeticWorkerReduction.lean) | Derive unfolding and both matcher branch selections once for the shared compiled worker shape; native addition and multiplication instantiate its checked syntax and branch typing. |
| [NatMulWorkerReduction.lean](../Research/NatMulWorkerReduction.lean), [NatMulReduction.lean](../Research/NatMulReduction.lean), [NatMulChecks.lean](../Research/NatMulChecks.lean) | Derive both complete native multiplication computation equations and independently compare them with the native kernel. |
| [ArithmeticMultiplicationRecursion.lean](../Research/ArithmeticMultiplicationRecursion.lean), [ArithmeticMultiplicationOne.lean](../Research/ArithmeticMultiplicationOne.lean) | Admit checked equality proofs of multiplication computation, supply mulZero and mulOne, and preserve all previous witnesses. |
| [NatAddWorkerReduction.lean](../Research/NatAddWorkerReduction.lean), [NatAddReduction.lean](../Research/NatAddReduction.lean) | Derive both native addition computation equations by composing wrapper, course-of-values, matcher, and worker reductions. |
| [NatArithmeticHistoryReduction.lean](../Research/NatArithmeticHistoryReduction.lean) | Identify the compiled worker's history projection with the preceding course-of-values call, including its expanded history type and universe conversion. |
| [ArithmeticAdditionRecursion.lean](../Research/ArithmeticAdditionRecursion.lean), [NatAddChecks.lean](../Research/NatAddChecks.lean) | Admit a checked opaque successor equality for reuse in arithmetic proofs; independently compare both complete computation equations with the native kernel. |
| [EqualityCombinators.lean](../Research/EqualityCombinators.lean), [ArithmeticAdditionLaws.lean](../Research/ArithmeticAdditionLaws.lean) | Derive symmetry and transitivity from equality transport; use checked natural induction to supply addAssoc and addComm, preserving all earlier witnesses. |
| [ArithmeticAdditionOrder.lean](../Research/ArithmeticAdditionOrder.lean) | Derive strict-order preservation by addition and normalize its implication to supply addLtAdd. |
| [ArithmeticDifference.lean](../Research/ArithmeticDifference.lean), [ArithmeticAdditionExistence.lean](../Research/ArithmeticAdditionExistence.lean) | Construct a bounded additive difference by order induction, checking existential elimination with the native eta-expanded predicate; supply addEqOfLt at its exact translated type. |
| [ArithmeticAdditionOne.lean](../Research/ArithmeticAdditionOne.lean) | Admit the successor/addition bridge with a checked proof under the interface's required Nat.add_one name. |
| [ArithmeticAdditionZero.lean](../Research/ArithmeticAdditionZero.lean) | Body-check the reflexivity proof using the derived computation, supply addZero at the exact translated type, and preserve the earlier six witnesses. |
| [NatAddMatcher.lean](../Research/NatAddMatcher.lean) | Check and admit Nat.add.match_1, the actual compiled pattern-matching helper in the pinned Lean version. Its admission is followed by the checked recursive worker and final addition definition. |
| [NatBelowInstances.lean](../Research/NatBelowInstances.lean), [NatArithmeticHistory.lean](../Research/NatArithmeticHistory.lean) | Instantiate below unfolding and computation at arbitrary universes, then specialize to the Nat → Nat arithmetic motive. Prove the successor-history projection well typed, including explicit universe normalization and unfolding. |
| [NatAddWorker.lean](../Research/NatAddWorker.lean), [NatAddDefinition.lean](../Research/NatAddDefinition.lean) | Check and admit the actual native Nat.add._f and Nat.add bodies. Construct the final ordered environment and prove the exact Nat.add lookup required by the arithmetic signature. This proves admission, not the seventeen arithmetic laws. |
| [NatMulMatcher.lean](../Research/NatMulMatcher.lean), [NatMulWorker.lean](../Research/NatMulWorker.lean), [NatMulDefinition.lean](../Research/NatMulDefinition.lean) | Check and admit native multiplication, its matcher, and its recursive worker. Reuse the proved generic worker and wrapper assembly from addition; prove exact addition/multiplication lookups in the resulting environment. |
| [NatLeAdmission.lean](../Research/NatLeAdmission.lean), [NatLeAdmissionChecks.lean](../Research/NatLeAdmissionChecks.lean), [NatLtDefinition.lean](../Research/NatLtDefinition.lean) | Construct the ordered native Nat.le package and both dependent recursor equations, compare native metadata and reduction right-hand sides, and safely admit Nat.lt with its exact arithmetic-signature lookup. General inductive admission remains separate. |
| [NatOrderProofs.lean](../Research/NatOrderProofs.lean) | Derive Nat.lt unfolding and n < succ n in the core typing relation. Supply zeroLtOne, the first of the seventeen arithmetic base witnesses, in the concrete environment and every extension of it. |
| [LogicalAdmission.lean](../Research/LogicalAdmission.lean), [LogicalAdmissionChecks.lean](../Research/LogicalAdmissionChecks.lean) | Construct ordered Eq/True/False/And/Or/Exists packages, with eighteen headers and six constructor equations checked against native Lean. Prove all twelve arithmetic-signature lookups and preservation of the earlier arithmetic environment. General inductive admission remains separate. |
| [LogicalDefinitions.lean](../Research/LogicalDefinitions.lean), [OpaqueAdmission.lean](../Research/OpaqueAdmission.lean) | Check the native Eq.ndrec and False.elim definitions and the native And.left/And.right theorem bodies, including beta conversions. Supply a safe history; theorem bodies are opaque. |
| [LogicalEliminators.lean](../Research/LogicalEliminators.lean) | Construct checked recursor proofs of the exact native Or.elim/Exists.elim propositions and admit them opaquely. These are alternative proofs, not replays of native private matchers. Prove every translated arithmetic sentence well typed in the concrete environment and preserve zeroLtOne. Supply every constructive logical lookup; ClassicalBase supplies the remaining classical interface. |
| [ClassicalAdmission.lean](../Research/ClassicalAdmission.lean), [ClassicalAdmissionChecks.lean](../Research/ClassicalAdmissionChecks.lean) | Construct ordered Iff/Nonempty/Subtype packages and check their metadata, nine headers, and three constructor equations against native Lean. Also verify the exact native declarations of all three permitted axioms. |
| [AxiomAdmission.lean](../Research/AxiomAdmission.lean), [ClassicalAxioms.lean](../Research/ClassicalAxioms.lean) | Admit the three exact standard axioms with checked headers and initialize quotient primitives. Quot.sound is a separate Prelude axiom, not a consequence of quotient initialization. Construct the concrete safe history and its ordered output. |
| [ClassicalInterface.lean](../Research/ClassicalInterface.lean) | Prove the concrete initial interface contains every protected name and every stored dependency, supplying HistoryAmalgamation.Ready for the completed admission rules. |
| [ExtensionalityPrelude.lean](../Research/ExtensionalityPrelude.lean) | Check and admit native rfl, congrArg, and Quot.liftOn, including equality-recursion beta conversions. Its quotient evaluator and final function-extensionality theorem are checked in the following modules. |
| [CoreEquationData.lean](../Research/CoreEquationData.lean) | Quote equation data with an unambiguous delimiter and reject incomplete elaboration before core conversion. This is syntax generation, not an equation-admission oracle. |
| [QuotientReduction.lean](../Research/QuotientReduction.lean), [FunctionSpace.lean](../Research/FunctionSpace.lean) | Derive typed quotient-lift computation in arbitrary well-formed contexts, dependent function spaces, and the pointwise-equality relation with its beta reductions. |
| [FunctionEvaluation.lean](../Research/FunctionEvaluation.lean), [FunctionEvaluationReduction.lean](../Research/FunctionEvaluationReduction.lean) | Check that evaluation respects pointwise equality and that the quotient evaluator recovers each represented function. |
| [FunctionExtensionality.lean](../Research/FunctionExtensionality.lean) | Check the exact exported native funext body, prove its typing, and admit it opaquely into the concrete environment. Function extensionality is derived from the quotient primitives and Quot.sound. |
| [ChoiceWitness.lean](../Research/ChoiceWitness.lean) | Construct a checked proof of the native witness-package proposition and admit native Classical.indefiniteDescription. The private auxiliary theorem uses a reconstructed Exists.elim proof of its exact native header. |
| [SubtypeDefinitions.lean](../Research/SubtypeDefinitions.lean), [SubtypeReduction.lean](../Research/SubtypeReduction.lean), [SubtypeProperty.lean](../Research/SubtypeProperty.lean) | Admit native Subtype.casesOn and Subtype.val, derive the constructor computation of val, and construct a checked proof of the native Subtype.property proposition. |
| [ChoiceDefinitions.lean](../Research/ChoiceDefinitions.lean) | Check and admit native Classical.choose and Classical.choose_spec, including the conversions between the projection and chosen value. |
| [BetaTypeTactic.lean](../Research/BetaTypeTactic.lean) | Synthesize ordinary core typing proofs with explicit beta conversions and semantic universe equality. It supplies proof terms, not a new checking oracle or axiom. |
| [ChoiceCongruence.lean](../Research/ChoiceCongruence.lean) | Check choice congruence for equal predicates, explicitly using core proof irrelevance to compare different existence proofs. Admit the helper opaquely. |
| [DiaconescuPrelude.lean](../Research/DiaconescuPrelude.lean), [DiaconescuPredicates.lean](../Research/DiaconescuPredicates.lean) | Check the constructive case split, True/False separation, and equality of the two choice predicates when the proposition holds. The predicate proof uses the admitted funext and propext. |
| [ExcludedMiddle.lean](../Research/ExcludedMiddle.lean) | Assemble Diaconescu's argument as core proof terms, admit native Not, and admit a checked proof of the exact native Classical.em header. Excluded middle is derived, not added as an axiom. |
| [ClassicalBase.lean](../Research/ClassicalBase.lean) | Fixed environment, ordering, arithmetic and logical signatures, sentence typing, and the zeroLtOne witness; independent of extension histories. |
| [ClassicalBaseExtensions.lean](../Research/ClassicalBaseExtensions.lean) | Construct ClassicalBase.bridge_context for extension histories, including protected names and closed support; preserves the existing theorem names. |
| [EnvironmentSignatures.lean](../Research/EnvironmentSignatures.lean) | Transport arithmetic and logical signatures along environment inclusion without importing history machinery. |
| [LogicalInterface.lean](../Research/LogicalInterface.lean), [ArithmeticInterface.lean](../Research/ArithmeticInterface.lean) | Named logical, equality, and induction assumptions shared by the target obligations and arithmetic-strength entry points. |
| [ConstantBatch.lean](../Research/ConstantBatch.lean) | General extension lemma for a finite manifest of fresh constants whose headers are typed in the base. |
| [ArithmeticAxiomCoreChecks.lean](../Research/ArithmeticAxiomCoreChecks.lean) | Frozen-manifest equality, original endpoint type, and native-kernel checks of all 105 constant headers and 40 equations. |
| [ArithmeticOrderBase.lean](../Research/ArithmeticOrderBase.lean) | Check and opaquely admit induction proofs of successor positivity and zeroLe. This supplies the second finite arithmetic witness and preserves zeroLtOne. |
| [ArithmeticTransitivity.lean](../Research/ArithmeticTransitivity.lean) | Check inductive transitivity for Nat.le, derive strict transitivity, and use checked excluded middle to construct the exact NNF arithmetic axiom. Supply ltTrans and preserve zeroLe and zeroLtOne. |
| [NatLeInduction.lean](../Research/NatLeInduction.lean) | Check a reusable endpoint-predicate wrapper for the dependent Nat.le recursor, performing the motive conversions once. |
| [ArithmeticSuccessorOrder.lean](../Research/ArithmeticSuccessorOrder.lean), [ArithmeticOrderSplit.lean](../Research/ArithmeticOrderSplit.lean) | Derive successor monotonicity and split non-strict order into equality or a successor inequality, using body-checked induction. Their exported proof bodies are checked directly by beta_type, including predicate conversion under function binders. |
| [ArithmeticPositiveOne.lean](../Research/ArithmeticPositiveOne.lean) | Supply oneLeOfZeroLt in Foundation's exact normal form, with a six-declaration safe history and preservation of the three earlier witnesses. No extra object-arithmetic axioms are used. |
| [ArithmeticTrichotomy.lean](../Research/ArithmeticTrichotomy.lean) | Prove strict successor monotonicity and zero/successor comparison cases, then use nested natural-number induction to supply ltTri. Preserve all four earlier witnesses in the extended environment. |
| [NatZeroTest.lean](../Research/NatZeroTest.lean), [NatPredecessor.lean](../Research/NatPredecessor.lean) | Admit a constructor discriminator and predecessor; derive both computation cases from the stored recursor equations, then check their proof bodies. |
| [ArithmeticIrreflexivity.lean](../Research/ArithmeticIrreflexivity.lean) | Prove predecessor monotonicity, successor cancellation, and exclusion of successor bounds at zero; derive ltIrrefl by induction and preserve the earlier five witnesses. |
| [ProductReduction.lean](../Research/ProductReduction.lean) | Derive native PProd.fst computation on a constructor from its definition, casesOn, and the stored recursor equation. Instantiate the rule at arbitrary universes and typed arguments, including the concrete product environment; this is needed for the arithmetic recursion implementation. |
| [Audit.lean](../Research/Audit.lean), [audit_all.py](../scripts/audit_all.py) | Named-result checks plus automatic discovery and axiom auditing of every research module, including private/generated declarations and modules missing from the umbrella import. |

The imported PA result is a completed application of existing mathematics.
The Lean4Lean endpoint is a theorem with substantial explicit hypotheses.
These are different accomplishments.

## The induction result

For an arithmetic formula P with a distinguished number variable, `arithmetic_induction`
constructs a proof of `∀ n, P(n)` from a proof of P(0) and a proof of
`∀ n, P(n) → P(succ n)`. The construction is the core expression
`Nat.rec (fun n => P(n)) base step`. The theorem proves this expression has
the translated universal proposition as its type, using Lean4Lean's actual
typing, substitution, and definitional-equality constructors.

P may contain arbitrarily nested quantifiers. The theorem assumes the twelve
signature lookups and one additional lookup giving `Nat.rec` its usual type;
it does not assume that the target satisfies an induction rule. This is a
formalization milestone, not a claim of a new mathematical induction principle.

The full schema connection is now proved in `SourceInduction.proves_scheme`.
It internalizes the induction rule, converts native implications to Foundation’s
negation normal form, transports the step from `n + 1` to `Nat.succ n` using
`Eq.ndrec` and `Nat.add_one`, and universally closes every free parameter.
This applies to all arithmetic predicates, so it includes the restricted IΣ₁
schema. It still assumes an ordered core environment, the logical signatures,
and the exact additional lookups for `Nat.rec`, `Eq.ndrec`, and `Nat.add_one`.

`ArithmeticStrength.independent_arithmetic` therefore replaces the infinite
arithmetic-strength hypothesis by proofs of the finite PA-minus theory, plus
those lookup facts. Equality is also fully derived in `EqualityAxioms.proves_equality`,
using the additional `Eq.refl` lookup. `PeanoMinusBase.Proofs` names seventeen
arithmetic sentences. Native proofs of all seventeen have been checked.
`NatOrderProofs.zeroLtOne` now supplies the first formal object-environment witness
and preserves it under environment extension. The complete collection of arithmetic witnesses for the standard admissible
environment remains unfinished. Those derivations add no arithmetic axioms;
the separate completed fixed-core result explicitly adds the eighteen axioms
listed above.

## Why the transfer works

For a target system L and an arithmetic translation, define T to have as its
axioms **every arithmetic sentence whose translation L proves**. This is stronger
than merely placing PA inside L: L might decide a sentence that PA cannot.

First prove that deduction from T corresponds to proof of the translated
sentence in L. Preservation of falsehood then transfers consistency from L to
T. If T is recursively enumerable and proves IΣ₁, Foundation supplies a sentence
independent of T. Provability correspondence and compatibility of negation make
its translation independent of L.

Foundation stores formulas in negation normal form. Its negation of
`∀ n, ∃ m, m = n + 1` becomes `∃ n, ∀ m, m ≠ n + 1`. Lean's negation is a
function to `False`. `NegationTranslation.negation_compatible` now proves the
direction required by the incompleteness transfer, including arbitrary nested
quantifiers; `negation_iff` proves both directions. `DerivationTranslation`
then translates every first-order sequent rule, including cut and fresh-variable
quantification, and handles target-provable axioms. Consequently both
`Obligations.negation` and `Obligations.deduction` are derived theorems, not
assumed fields.

The endpoint returns an arithmetic sentence together with a proof that its
translation has type `Prop`, and proofs that neither it nor its negation has a
target proof. Untypable expressions cannot serve as the witness.

## Remaining mathematical work

1. **Complete the target theory.** The non-inductive safe declaration rules,
   quotient admission, and exact classical axiom whitelist now have a completed
   specification and exact certificates. The pinned upstream formal
   inductive-admission specification is unfinished; completing or replacing it
   faithfully remains necessary for the full target. A finite snapshot and all
   admissible future declarations also need a justified correspondence.
   Amalgamation and deduction closure are now proved for the completed rules
   over a finite interface satisfying `HistoryAmalgamation.Ready`: all protected
   names and every name mentioned in the stored interface must already exist.
   Full inductive admission must be integrated with enumeration, renaming,
   replay, and this common-history argument. `NatAdmission` constructs the
   concrete Nat package and proves its generated declarations/equations ordered;
   it does not supply the missing general inductive specification. Concrete
   PUnit/PProd, Nat.le, and Eq/True/False/And/Or/Exists packages are now
   also constructed, as are Iff/Nonempty/Subtype for classical reasoning. The native Nat.recOn,
   Nat.casesOn, Nat.below, PProd.casesOn, PProd.fst, and PProd.snd definitions
   have separate checked headers/bodies and safe definition-admission steps.
   Except for Nat, these concrete inductive packages are not yet branches of
   the general admission relation.
   `WrapperAdmission` adds a name-parametric generator for the exact schema
   `Wrap (A : Sort u) : Sort (max 1 u)` with one constructor `A → Wrap A`.
   Its recognizer is sound and accepts every generated declaration; its finite
   update agrees with the abstract update, rejects collisions, and succeeds for
   pairwise distinct fresh names. Successful admission preserves ordering and
   prior observations, without caller-supplied header or recursor typing proofs.
   Native checks cover the headers, metadata, and complete computation equation.
   This does not establish consistency or generic native correspondence, and
   this schema is now integrated into histories, effective enumeration, renaming,
   replay, and the concrete extension-system incompleteness theorem.
   `UnaryInductiveAdmission` now adds the exact recursive unary schema, including
   both dependent equations, exact recognition, effective updates, renaming, and
   replay. Its specialization agrees with `NatAdmission`. This is still a closed
   catalog, not a generic inductive compiler or native correspondence theorem.
2. **Establish the signature.** The twelve arithmetic lookup facts are now
   supplied for a concrete ordered environment. `LogicalEliminators.sentence_typed`
   proves every translated arithmetic sentence has type Prop there, without a
   signature hypothesis. Native addition/multiplication, their workers, and
   Nat.brecOn dependencies are checked; the concrete Nat.le package and admitted
   Nat.lt provide order. Six logical inductive packages complete the syntax.
   Eq.ndrec, False.elim, And.left, And.right, Or.elim, and Exists.elim also have
   body-checked admission histories. Or.elim and Exists.elim use reconstructed
   proofs of the exact native propositions, admitted opaquely.

   Construction exposed an earlier signature mismatch: native Exists.elim
   retains `Exists (fun x => p x)`. `ExistentialRules.existsElimType` now matches
   that header exactly, and its elimination proof explicitly uses core eta
   conversion. The earlier native signature test only compared definitional
   equality and could not detect this distinction.

   The exact standard propext, Classical.choice, and Quot.sound axioms now have
   checked admission steps. Quotient initialization is separate: it adds four
   primitives and their computation equation, not Quot.sound. The earlier
   two-axiom policy omitted that separate Prelude declaration; the whitelist,
   primitive-recursive checker, protected names, renaming, and amalgamation
   proofs have been corrected together. Forged quotient axiom declarations
   remain rejected.

   `ClassicalInterface.ready` now supplies the finite-interface readiness facts.
   Native rfl, congrArg, and Quot.liftOn are also admitted. The exact native
   funext body now has a core typing proof and an opaque admission step: its
   quotient evaluator respects pointwise equality and recovers represented
   functions. Native Classical.indefiniteDescription, Classical.choose, and
   Classical.choose_spec are also admitted. The supporting subtype value
   projection has a checked computation rule and a body-checked property theorem.
   The private witness-package theorem and Subtype.property use reconstructed
   proofs of their exact native headers, admitted opaquely. The checked Diaconescu
   construction now derives excluded middle and admits it under the exact native
   Classical.em header. Choice congruence explicitly checks proof irrelevance.

   This exposed another exact-header distinction: native Classical.em retains
   the Not constant. The bridge signature now matches that header, includes the
   defining equation of Not, and explicitly converts Not p to p → False. As with
   Exists.elim, a native definitional-equality comparison alone did not detect
   the earlier structural mismatch. Exact exported-header equalities now check it.

   `ClassicalBase.bridge_context` supplies the concrete ExtensionBridge.Context,
   including all logical facts and closed-support readiness. Full safe inductive
   admission and the Nat.add_one theorem required by the induction translation
   remain separate obligations.
3. **Connect computability to arithmetic consequences.** For every finite
   environment, exact numerical proof certificates and recursive enumerability
   of all core judgments are now proved. This includes explicit encodings of
   names, expressions, rules, and lists of proof steps; a finite-witness proof
   establishes primitive-recursiveness of semantic universe equality. The
   arithmetic translation and extraction of closed proof terms are now also
   proved computable, and an actual `ArithmeticCertificates` instance is
   constructed for every finite environment. `ExtensionArithmetic.certificates`
   now also supplies exact certificates for arithmetic provability after any
   finite history of the completed rules, including wrapper and recursive unary admission. Enumeration therefore
   no longer requires fixing the final environment. Adding full inductive
   admission to this development remains work; an arbitrary infinite `VEnv`
   is not covered merely by the finite-support theorem.
4. **Prove the finite arithmetic base.** The complete Foundation induction
   schema is now derived, including NNF implication, addition by one, and
   universal closure. What remains here is target proofs of PA-minus’s finite
   arithmetic axioms and establishing the standard constant lookups used by
   that construction. All equality axioms are now derived from `Eq.refl` and
   `Eq.ndrec`. `PeanoMinusBase.Proofs` lists seventeen arithmetic sentences.
   `NatOrderProofs.zeroLtOne`, `ArithmeticOrderBase.zeroLe`, and
   `ArithmeticTransitivity.ltTrans`, `ArithmeticPositiveOne.oneLeOfZeroLt`, and
   `ArithmeticTrichotomy.ltTri`, `ArithmeticIrreflexivity.ltIrrefl`, and
   `ArithmeticAdditionZero.addZero`, `ArithmeticAdditionLaws.addAssoc`, and
   `ArithmeticAdditionLaws.addComm`, `ArithmeticAdditionOrder.addLtAdd`, and
   `ArithmeticAdditionExistence.addEqOfLt`, `ArithmeticMultiplicationRecursion.mulZero`,
   and `ArithmeticMultiplicationOne.mulOne` supply thirteen actual object-theory witnesses.
   Multiplication associativity, commutativity, positive-factor monotonicity, and
   distributivity remain.
   `ArithmeticAdditionOne` supplies the checked `Nat.add_one` bridge.
   Native kernel checks of all translations remain separate evidence.
   `ArithmeticStrength.isigma_one` then supplies
   the full IΣ₁ axiom obligation.

For a fixed core environment, `independent_arithmetic_of_obligations` completes
the argument once its obligations are supplied. `ExtensionBridge.independent_of_finite_base`
now also completes it for all histories of the supported rules, given its explicit
initial-interface facts and arithmetic witnesses. The initial-interface record
is now constructed for ClassicalBase.objects. Four multiplication witnesses still need construction, and the admission relation must
cover full Lean inductives. The intended final theorem retains target consistency as its
sole mathematical assumption; it does not establish that consistency internally.

## Upstream specification gap

At the pinned revision, `Lean4Lean/Theory/Inductive.lean` defines both
`VInductDecl.WF` and `VEnv.addInduct` with `sorry`; the dependent environment
well-formedness development therefore cannot serve as a completed foundation.
These modules are excluded from this project's trusted import graph. We use
completed expression, declaration-data, typing, and weakening definitions.
The [upstream master specification](https://github.com/digama0/lean4lean/blob/master/Lean4Lean/Theory/Inductive.lean)
was rechecked on 2026-11-16 and still contains both placeholders; upgrading the
pin alone does not remove this gap.

There is also a safety distinction: the raw mutual-definition rule can type a
circular declaration `loop : False := loop`. The runtime declaration checker
rejects safe mutually recursive definitions; its raw formal environment erases
that safety distinction. `DeclarationPolicy.circular_block_proves_false`
checks the circular-block premises and resulting False proof without importing
the unfinished admission specification. Our policy rejects those blocks, but
that filter alone is not a completed safe-inductive specification.

## Build and inspect

This package uses **Lean 4.35.0**. Run commands from `research/foundation/`
(the parent of this document's directory), so elan selects its toolchain rather
than the learning project's 4.24.0.

For a fresh dependency setup with elan and Lake installed:

```bash
bash scripts/bootstrap.sh
```

The script fetches pinned dependencies, Mathlib's compiled cache, and Foundation's
cache before building. The installed caches in this workspace occupy several
gigabytes. For subsequent validation:

```bash
bash scripts/check.sh
```

The check builds with warnings treated as failures and reruns both the named-result
and all-module axiom audits. `scripts/audit_all.py` discovers and builds every
`Research/**/*.lean` module, then audits all its loaded declarations. A new module
does not need to be manually added to `Research.lean` to be covered. The script
also rejects extension-history dependencies in the fixed-core import closure.
The accepted axiom dependencies are only `propext`, `Classical.choice`, and
`Quot.sound`; some results use fewer. `sorryAx` is rejected. This audit does not
discharge explicit theorem parameters: inspect `LeanTarget.Obligations` too.

The fixed-core endpoint imports `ClassicalBase`, while the extension-history
facts live in `ClassicalBaseExtensions`. For proof construction, `LogicalInterface`
and `ArithmeticInterface` collect the repeated assumptions as named fields.
The binder refactor reuses `QuantifiedLogic.predicate_at_fresh` in parameterized
induction; it changes neither the `VExpr` representation nor the generated proof
term. The incompleteness-transfer and certificate representations are unchanged.

`ArithmeticAxiomCoreChecks` additionally asks the running kernel to check every
stored constant header and defining equation. The seventeen object arithmetic
axioms map to their independently proved native counterparts. These are finite
integration checks, not a formal correspondence theorem or a consistency proof.

The elaborator in `KernelChecks.lean` evaluates a syntax-generating program,
then ordinary kernel checking validates the generated theorem types and proofs.
It does not use native evaluation to certify that a proposition is true.

## Dependency revisions and compatibility

- Foundation: `fbcfee52cb4a892087fa978366282a9ebd844f29`, pinned in `lakefile.toml`.
- Lean4Lean: `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`, vendored with its license
  and [provenance record](../vendor/lean4lean/UPSTREAM.json).
- Transitive dependencies are recorded in `lake-manifest.json`; retain it when
  sharing the project.

The Lean4Lean snapshot originally targets Lean 4.33.0-rc2. The
[compatibility patch](../patches/lean4lean-v4.35.patch) removes an obsolete
`cond_eq_ite` rewrite and replaces deprecated `if_pos`/`if_neg` names with their
current equivalents. It also replaces the upstream tree-map `all` and `any`
axioms with checked proofs using the standard library. The six modified files
are listed in the provenance record, together with the patch hash. The
definitions of core expressions and typing rules are unchanged. Only the
imported dependency graph is validated under 4.35.0, not every module or
executable in the vendored repository.

The canonical normalizer’s completeness theorem now passes the standard axiom
audit. The upstream fast `isEquiv'` entry point still relies on additional
assumptions about opaque native operations; our checker deliberately uses the
canonical normalizer directly. Other assumptions in `Verify/Axioms.lean` are
present in imported modules but are not dependencies of our audited results.

The original standard-library learning project remains separately buildable
from the workspace root with `lake build --wfail`.
