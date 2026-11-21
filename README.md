# Formalizing Incompleteness

**A Lean research project on the limits of formal proof.**

The goal is to formalize **generic incompleteness in Lean**: a reusable framework
for showing that suitably expressive, effectively presented, consistent formal
systems cannot decide every statement in their language. We want the encodings,
proof rules, and hypotheses to be explicit enough to check—and clear enough to
understand.

This is an active, AI-assisted research project. It began with a small graph
reachability exercise and a question about Gödel's theorem. The questions got
bigger. The insistence on checking the proofs stayed.

**Current status:** a general incompleteness-transfer theorem and several
supporting constructions are checked. A fixed Lean4Lean core with arithmetic
axioms and its supported declaration histories provide completed concrete case studies.
The broader framework and its
application to a full specification of Lean remain research in progress.

## The research direction

The mathematical starting point is the Gödel–Rosser phenomenon:

> A consistent, effectively axiomatized theory with enough arithmetic has a
> statement that it can neither prove nor refute.

Published formalizations already establish this mathematics. We build on that
work to connect the general theorem to explicitly represented proof systems:
what their expressions mean, what counts as a proof, how proofs can be
enumerated, and how arithmetic is interpreted inside them.

The intended outcome is a reusable route from a specified proof system to an
incompleteness theorem, with the required conditions proved for each application.
Lean's own formal foundations are a long-term application. The fixed arithmetic
core is a milestone along that route, rather than the scope of the whole project.

## Completed subgoals

Each item below is backed by Lean code. The scope column matters: a checked
general theorem can still require substantial work to instantiate.

| Subgoal | What is checked | Scope |
| --- | --- | --- |
| Apply published incompleteness | [Peano arithmetic is incomplete](research/foundation/Research/Published.lean). | Reuses Foundation's theorem and its PA instance. |
| Build a generic transfer theorem | [Transfer incompleteness to a target proof system](research/foundation/Research/Transfer.lean) through its arithmetic consequences. | Requires an arithmetic bridge, effective enumeration, arithmetic strength, and consistency. |
| Translate arithmetic and its proofs | [Syntax](research/foundation/Research/LeanSyntax.lean), [substitution](research/foundation/Research/Substitution.lean), [deduction](research/foundation/Research/DerivationTranslation.lean), and [induction](research/foundation/Research/SourceInduction.lean). | Derived in the formal core under explicit environment/interface assumptions. |
| Establish effective enumeration | [Computable numerical certificates](research/foundation/Research/ArithmeticCertificateInstance.lean) capture all arithmetic proofs in a finite core environment. | Both soundness and completeness are proved; certificates lose no derivations. |
| Complete a concrete application | [Conditional incompleteness of a fixed Lean4Lean core](research/foundation/Research/ArithmeticAxiomCore.lean) with explicit arithmetic axioms. | Every construction is supplied; consistency is the sole remaining hypothesis. |
| Extend the argument beyond one environment | [Conditional incompleteness over supported declaration histories](research/foundation/Research/ExtensionBridge.lean). | Covers the implemented admission rules, with explicit initial-interface, arithmetic, and consistency assumptions. |
| Generate restricted inductive packages | [Polymorphic wrappers](research/foundation/Research/WrapperAdmissionChecker.lean) and [recursive unary types](research/foundation/Research/UnaryInductiveChecker.lean), with generated dependent recursors and computation equations. | Integrated into histories, effective enumeration, renaming, and replay; general, indexed, and mutual inductives remain open. |
| Complete an extensible application | [Conditional incompleteness across all supported histories](research/foundation/Research/ArithmeticAxiomExtensions.lean) starting from the fixed arithmetic core. | Consistency of the entire extension system is the sole hypothesis, including histories that introduce either supported inductive schema and use it in later definitions. |

The concrete case study returns a **well-typed arithmetic proposition** with no
proof of either it or its negation in the specified system. Its eighteen added
axioms are object-system data, distinct from the host Lean axioms used to check
the metatheorem. The [research overview](research/foundation/README.md) explains
this result; the [exact axiom manifest](research/foundation/docs/reference.md#exact-scope-of-the-fixed-system)
defines its boundaries.

The extension result quantifies over **every finite permitted declaration history**.
Its consistency assumption covers that whole growing system; consistency of the
starting environment alone is not enough. A [checked example](research/foundation/Research/WrapperHistoryChecks.lean)
introduces a wrapper and then defines a value containing a natural number. A
[recursive example](research/foundation/Research/UnaryInductiveHistoryChecks.lean)
introduces a fresh unary datatype and then uses its recursor in a checked definition.

## Open work

- **Complete the standard-Lean application.** Finish the required declaration
  admission machinery, including general inductive admission, and the arithmetic
  proofs for the intended standard environment. Eleven of the seventeen PA-minus
  base witnesses now have modeled proofs without the extra arithmetic axioms;
  the six multiplication witnesses remain. The successor/addition bridge is also proved.
- **Establish the intended correspondence.** Connect the formal target precisely
  to the Lean theory being claimed, beyond the finite native integration checks.
- **Make the framework easier to reuse.** Improve interfaces, proof construction,
  and examples so further applications can share the same argument.

We have not proved incompleteness of all standard Lean, proved our target core's
consistency, or extracted a readable explicit independent sentence. Consistency
remains an explicit hypothesis in the target-system results. The
[technical reference](research/foundation/docs/reference.md#remaining-mathematical-work)
records the outstanding mathematical work in detail.

## The argument in one picture

For a target system T with a suitable arithmetic translation:

```text
Assume T is consistent
                  │
                  ▼
Collect the arithmetic sentences whose translations T proves
                  │
                  ▼
Prove effective enumeration, arithmetic strength,
and consistency of that arithmetic theory
                  │
                  ▼
Apply Foundation's published Gödel–Rosser theorem
                  │
                  ▼
Transfer an independent arithmetic sentence back to T
```

Lean checks the argument **about T**. What counts as a proof **inside T** is part
of the target's specification. In our Lean-core application, it is a closed term
in Lean4Lean's formal typing relation. Keeping these two levels separate is
essential.

## Where to start reading

- **The main idea:** [Transfer.lean](research/foundation/Research/Transfer.lean)
  is the compact mathematical center of the project.
- **The concrete milestone:** [ArithmeticAxiomCore.lean](research/foundation/Research/ArithmeticAxiomCore.lean)
  assembles the fixed environment and its incompleteness theorem.
- **The extensible milestone:** [ArithmeticAxiomExtensions.lean](research/foundation/Research/ArithmeticAxiomExtensions.lean)
  supplies the concrete starting interface for incompleteness across checked histories.
- **The architecture:** the [research overview](research/foundation/README.md)
  maps the main constructions; the [technical reference](research/foundation/docs/reference.md)
  contains the full module inventory.
- **A gentler introduction:** [FirstProof.lean](VibeMath/FirstProof.lean) and
  [FourSix.lean](VibeMath/FourSix.lean) develop graph-reachability proofs.
  [Incompleteness.lean](VibeMath/Incompleteness.lean) explores an abstract diagonal
  argument and a counterexample showing why its hypotheses matter.

## Run it

You need Lean managed by `elan`/Lake; the research checks also use Python 3.
The two packages pin different Lean versions, so run commands in the indicated
directory.

**Learning examples — Lean 4.24.0:**

```bash
lake build --wfail
```

**Research — Lean 4.35.0, first build:**

```bash
cd research/foundation
bash scripts/bootstrap.sh
bash scripts/check.sh
```

The first research build downloads pinned dependencies and compiled caches;
allow several gigabytes of disk space. Subsequent checks reuse those caches.

**Check both packages from the repository root:**

```bash
bash scripts/check.sh
```

The checks build with warnings treated as failures, audit every research module
for unexpected host axioms, check the fixed-core dependency boundary, and verify
that the refactored environment and endpoint match the original specification.
They also check aggregate imports and run Batteries' library linters. Public
definitions are documented; the only linter exceptions concern compiler-generated
instance names, with the reasons recorded in the [check notes](research/foundation/scripts/README.md).
The only permitted host axiom dependencies are `propext`, `Classical.choice`, and
`Quot.sound`. An axiom audit does not discharge explicit theorem hypotheses.

## Quality and contributions

We take guidance from CSLib and cslib-frontier: reusable APIs, readable proofs,
and careful review of what a theorem actually says. The
[standards comparison](docs/quality.md) describes the checks we enforce and the
remaining gaps. See [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow and
[CODESTYLE.md](CODESTYLE.md) for Lean conventions. GitHub Actions is configured
to run the checks on pushes and pull requests.

## Repository map

```text
VibeMath/                         Small, readable learning examples
research/foundation/Research/     Formalization and kernel integration checks
research/foundation/docs/         Detailed mathematical and module reference
research/foundation/vendor/       Pinned Lean4Lean source and original notices
research/foundation/patches/      Recorded compatibility patches
research/scratch/                Unfinished work, excluded from Lean builds
scripts/                         Whole-project checks and secret scanning
```

`.lake/` directories contain reproducible dependency/build caches. `outputs/`
contains local presentation experiments. Both are ignored; neither is needed
in a source distribution.

The `VibeMath` directory, package names, and Lean namespaces retain the name of
the original learning project.

## Secret checks

With [Gitleaks](https://github.com/gitleaks/gitleaks) installed:

```bash
bash scripts/check-secrets.sh
```

This scans the working tree, including vendored source and scratch files, with
findings redacted. It excludes dependency/build caches and Git metadata; if this
directory has its own Git repository, it also scans all local refs' history.
The proof checks do not require Gitleaks.

## Built on published work

- [Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies the
  formal arithmetic and Gödel–Rosser theorem.
- [Lean4Lean](https://github.com/digama0/lean4lean) supplies the core expression
  datatype and typing relation.
- [Mathlib](https://github.com/leanprover-community/mathlib4) supplies mathematical
  infrastructure through Foundation.

We reuse these results rather than claiming a new proof of Gödel's theorem.
Exact revisions, local patches, and third-party license information are linked
in the [research overview](research/foundation/README.md#dependencies-and-provenance).

## License

Original code and documentation are licensed under [Apache-2.0](LICENSE).
Third-party code retains its original licenses and attribution; see [NOTICE](NOTICE)
and the [dependency provenance](research/foundation/README.md#dependencies-and-provenance).
