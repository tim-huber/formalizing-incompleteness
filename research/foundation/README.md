# Formalizing Incompleteness — research package

[Repository overview](../../README.md) · [Technical reference](docs/reference.md)

This package develops the proof-system interfaces, arithmetic translations, and
certificate machinery for the project's broader goal: generic incompleteness
arguments formalized in Lean. It builds on Foundation's published Gödel–Rosser
theorem and uses Lean4Lean as a concrete formal target.

The general [transfer theorem](Research/Transfer.lean) is checked, as are the
[PA application](Research/Published.lean) and the fixed-core application below.
The [extension-history framework](Research/ExtensionBridge.lean) now also has a
[concrete application](Research/ArithmeticAxiomExtensions.lean) to that same base,
including the supported wrapper and recursive unary inductives. Applying this infrastructure to a
full specification of standard Lean remains open research.

## Completed concrete milestone

[`ArithmeticAxiomCore.independent_arithmetic`](Research/ArithmeticAxiomCore.lean)
has one argument: consistency of the specified object system. Its conclusion
provides an arithmetic sentence whose translation:

- has type `Prop` in the fixed environment;
- has no closed proof term in that environment;
- has no closed proof term of its negation in that environment.

Provability is existence of a term satisfying `Lean4Lean.VEnv.HasType`.
Well-typedness is part of the conclusion, so malformed syntax cannot serve as
the independent statement.

The environment is `extraAxioms ++ ClassicalBase.objects`. Its single production
manifest adds seventeen translated PA-minus arithmetic sentences plus the
normalized `Nat.add_one` proposition. Equality and induction are derived from
the core rules. The [full axiom list and scope](docs/reference.md#exact-scope-of-the-fixed-system)
fix precisely which system is being studied.

**Consistency is assumed, not proved.** This theorem concerns the fixed
environment, not all subsequent declarations or the whole standard Lean theory.
It is an existence theorem; no readable explicit Rosser sentence has been
extracted.

## Completed extensible milestone

[`ArithmeticAxiomExtensions.independent_arithmetic`](Research/ArithmeticAxiomExtensions.lean)
starts from exactly the same arithmetic environment, but permits proofs to add
any finite history of the supported declarations. The result supplies a
well-typed arithmetic sentence unprovable and irrefutable across **all** those
histories. Its only argument is consistency of the entire extension system.
That assumption is not replaced by consistency of the initial environment.

The inductive branch accepts two exact schemas:

- A polymorphic wrapper `Wrap (A : Sort u) : Sort (max 1 u)` with constructor
  `mk : A → Wrap A`.
- A recursive unary type `T : Type` with constructors `zero : T` and
  `succ : T → T`.

The generators supply every header and dependent recursor equation. Exact
recognition and finite updates are proved primitive recursive; the history
checker remains sound and complete. A shared namespace prefix moves related
names together, including each generated `.rec` name, while fixing the initial
interface. Checked replay constructs a common history.

[`WrapperHistoryChecks`](Research/WrapperHistoryChecks.lean) introduces a wrapper
and then defines a value storing `Nat.zero`.
[`UnaryInductiveHistoryChecks`](Research/UnaryInductiveHistoryChecks.lean)
introduces a recursive type and then checks a definition using its recursor.
Both start from the concrete arithmetic base and have numerical certificates.
Checks reject repeated installation, internal name collisions, and malformed
recursive declarations. General recursive, indexed, and mutual inductives remain
outside the implemented admission relation.

## Follow the construction

| Layer | Main entry point | Purpose |
| --- | --- | --- |
| Published result | [Published.lean](Research/Published.lean) | Apply Foundation's incompleteness theorem, including the PA instance. |
| Mathematical bridge | [Transfer.lean](Research/Transfer.lean) | Apply Gödel–Rosser to the target's own arithmetic consequences. |
| Syntax | [LeanSyntax.lean](Research/LeanSyntax.lean) | Translate arithmetic into actual Lean4Lean expressions. |
| Proof rules | [ContextualLogic.lean](Research/ContextualLogic.lean) | Derive natural-deduction rules with actual core proof witnesses. |
| Certificates | [ArithmeticCertificateInstance.lean](Research/ArithmeticCertificateInstance.lean) | Prove computable checking captures all arithmetic proofs in a finite environment. |
| Arithmetic strength | [PeanoMinusBase.lean](Research/PeanoMinusBase.lean) | Combine the finite arithmetic base with derived equality and induction. |
| Fixed environment | [ClassicalBase.lean](Research/ClassicalBase.lean), [ConstantBatch.lean](Research/ConstantBatch.lean) | Construct the core and add fresh, well-typed axiom headers. |
| Extensible assembly | [ArithmeticAxiomExtensions.lean](Research/ArithmeticAxiomExtensions.lean) | Supply the concrete interface and arithmetic facts for incompleteness over all supported histories. |
| Fixed assembly | [ArithmeticAxiomCore.lean](Research/ArithmeticAxiomCore.lean) | Supply every obligation and state the completed conditional result. |

[LogicalInterface](Research/LogicalInterface.lean) and
[ArithmeticInterface](Research/ArithmeticInterface.lean) collect the required
capabilities as named fields. The separate
[ClassicalBaseExtensions](Research/ClassicalBaseExtensions.lean) module contains
readiness facts for the larger declaration-history project. The fixed theorem
does not import that history machinery.

## Build and verify

Run these commands from this directory. The package pins Lean 4.35.0 and needs
`elan`/Lake and Python 3.

```bash
# First build: fetch pinned dependencies and their compiled caches.
bash scripts/bootstrap.sh

# Routine verification, including audits even when builds are cached.
bash scripts/check.sh
```

The check performs:

1. A full build with warnings treated as failures.
2. Explicit axiom checks for the principal results.
3. Automatic discovery, building, and axiom auditing of every research module,
   including modules absent from `Research.lean` and private/generated declarations.
4. A check of Lean's import metadata to prevent extension-history dependencies
   from entering the fixed-core endpoint.

The allowed host axioms are `propext`, `Classical.choice`, and `Quot.sound`.
`sorryAx` and other unexpected dependencies fail the audit. Explicit assumptions
in theorem statements remain assumptions regardless of the axiom audit.

[`ArithmeticAxiomCoreChecks`](Research/ArithmeticAxiomCoreChecks.lean) proves
equality with the frozen pre-refactor axiom manifest and checks the original
endpoint with consistency as its only argument. It also checks all 105 constant
headers and 40 defining equations against native Lean. The seventeen object
arithmetic axioms map to independently proved native counterparts. These finite
integration checks are not a general correspondence theorem or a consistency proof.

## Continuing research

The broader project aims for reusable incompleteness arguments across explicitly
specified formal systems, with standard Lean as a long-term application. General
inductive admission and the full standard arithmetic environment remain
unfinished. The fixed-core theorem is a completed test of the approach; those
remaining tasks are part of extending its reach.

The two checked schemas share the [`GeneratedPackage`](Research/GeneratedPackage.lean)
infrastructure: insertion, freshness, monotonicity, replay, finite realization,
primitive recursiveness, and permutation transport. This infrastructure does not
admit arbitrary packages: each supported schema still needs its own generator,
exact recognizer, and typing proof. The recursive unary schema specializes
exactly to the earlier concrete Nat package. Native checks compare generated
headers, metadata, and both complete equations with Lean's output.

This remains a bounded step toward general admission. Ordering and well-typed
equations alone do not establish consistency, and finite native comparisons do
not establish a general correspondence theorem.

The arithmetic branch has now constructed thirteen of the seventeen PA-minus
witnesses inside the modeled environment, without the extra object-arithmetic
axioms: `zeroLe`, `zeroLtOne`, `ltTrans`, `oneLeOfZeroLt`,
[`ltTri`](Research/ArithmeticTrichotomy.lean),
[`ltIrrefl`](Research/ArithmeticIrreflexivity.lean),
[`addZero`](Research/ArithmeticAdditionZero.lean),
[`addAssoc` and `addComm`](Research/ArithmeticAdditionLaws.lean),
[`addLtAdd`](Research/ArithmeticAdditionOrder.lean),
[`addEqOfLt`](Research/ArithmeticAdditionExistence.lean),
[`mulZero`](Research/ArithmeticMultiplicationRecursion.lean), and
[`mulOne`](Research/ArithmeticMultiplicationOne.lean). Trichotomy uses nested induction;
irreflexivity uses predecessor cancellation and a zero discriminator whose computation
is proved from the recursor equations. Both addition computation equations are derived from the actual
compiled wrapper and worker. The successor equation has a
[checked opaque equality proof](Research/ArithmeticAdditionRecursion.lean) for reuse
in arithmetic induction proofs. Associativity and commutativity follow by checked induction using those equations
and equality transport. The [successor-as-addition-by-one bridge](Research/ArithmeticAdditionOne.lean)
is also proved and admitted under the interface's required name. Addition preserves
strict order by induction; bounded differences are constructed by order induction
with explicit existential elimination. All order-only and addition axioms are
covered. Both native multiplication computation equations are now derived with
the same worker-reduction mechanism, supplying multiplication by zero and one.
Four witnesses remain: multiplication associativity, commutativity, strict
monotonicity for a positive factor, and distributivity.
The native course-of-values and case-analysis wrappers now have both computation
equations derived inside the model and available at arbitrary universes, supporting
the checked addition and multiplication computations.

The [technical reference](docs/reference.md) preserves the full module inventory,
induction construction, transfer argument, upstream specification gaps, and
remaining mathematical work. [Scratch work](../scratch/README.md) is explicitly
outside the checked source tree.

## Dependencies and provenance

| Dependency | Pinned source |
| --- | --- |
| Foundation | [`fbcfee52cb4a892087fa978366282a9ebd844f29`](https://github.com/FormalizedFormalLogic/Foundation/tree/fbcfee52cb4a892087fa978366282a9ebd844f29) |
| Lean4Lean | [`67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3), vendored locally |
| Transitive dependencies | [lake-manifest.json](lake-manifest.json) |

Lean4Lean's original toolchain is Lean 4.33.0-rc2; our compatibility changes for
4.35.0 are recorded in the [patch](patches/lean4lean-v4.35.patch) and
[provenance record](vendor/lean4lean/UPSTREAM.json). Its
[original license](vendor/lean4lean/LICENSE) and source notices are preserved.
Only the imported portion of the vendored library is validated by this project.

The [published-foundations section](docs/reference.md#published-foundations)
links the papers and distinguishes their contributions from this project's bridge.
