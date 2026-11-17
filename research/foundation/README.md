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
including the supported wrapper inductives. Applying this infrastructure to a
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

The new inductive branch accepts precisely a nonrecursive wrapper
`Wrap (A : Sort u) : Sort (max 1 u)`, with constructor `mk : A → Wrap A`.
The generator supplies all headers and the dependent recursor equation.
Recognition and finite updates are proved primitive recursive; the history
checker remains sound and complete. To combine histories, a shared fresh
namespace prefix moves related names together, including `Wrap.rec`, while
fixing the initial interface. Checked replay then constructs a common history.

[`WrapperHistoryChecks`](Research/WrapperHistoryChecks.lean) introduces a wrapper
over the concrete arithmetic base and then admits a definition storing `Nat.zero`.
It also checks acceptance of the inductive history entry and rejection of a
repeated installation. General recursive, indexed, and mutual inductives remain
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

A first reusable inductive schema is now checked:
[`WrapperAdmission`](Research/WrapperAdmission.lean) generates the package for
`Wrap (A : Sort u) : Sort (max 1 u)` with constructor `mk : A → Wrap A`.
The names are inputs; the headers and dependent computation equation are
constructed by the implementation. The [executable checker](Research/WrapperAdmissionChecker.lean)
recognizes exactly that schema and rejects occupied names. Its soundness theorem
preserves ordering and prior environment observations. Native integration checks
compare the generated package with a Lean declaration and kernel-check the equation.
This is a bounded step toward general admission: it does not yet support recursion,
indices, or multiple constructors. Integration with histories, enumeration, renaming,
and replay is complete for this exact schema.
Ordering and well-typed equations alone do not establish consistency.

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
