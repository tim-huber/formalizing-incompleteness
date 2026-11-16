# Contributing

This is a research project. Small, useful experiments are welcome; claims about
what they prove should be precise. The goal is a reusable incompleteness
framework, with the fixed arithmetic core as one concrete application.

## Before changing a proof

Search Foundation, Mathlib, Lean4Lean, and nearby project modules for an existing
definition or argument. Prefer a shared lemma when it simplifies real callers;
avoid adding an abstraction without a concrete use. See [CODESTYLE.md](CODESTYLE.md).

Write the intended statement before the proof. Identify the target proof system,
its notion of consistency, its arithmetic interpretation, and every extra
hypothesis. For a published result, record the source version and section or
theorem number, then explain how its assumptions map to the Lean statement.
Distinguish reuse of a published theorem from original constructions.

## Checks

After the [initial setup](README.md#run-it), run from the repository root:

```bash
python3 scripts/check_imports.py --write  # after adding/removing a Lean module
bash scripts/check.sh
bash scripts/check-secrets.sh           # requires Gitleaks
```

The proof check builds both pinned toolchains with warnings as failures, audits
every research declaration's host axioms, checks the fixed-core import boundary,
runs the integration checks, and runs Batteries' environment linters. Aggregate
imports must include every local module. Scratch `.lean.txt` files are explicitly
outside this guarantee. Vendored code keeps its upstream conventions and provenance.

For a focused edit, build its module first inside the appropriate package. Run the
full check before calling the change complete. Update the README's subgoal table
and the technical reference when a result's scope changes.

GitHub Actions runs these checks on pushes to `main` and pull requests, with
additional workflow/shell checks and a redacted secret scan. A local pass is not
evidence that a hosted run has succeeded.

## Review the mathematics, then the API

- Read the actual statement and the definitions it depends on. Do the name,
  docstring, and README describe that statement, including its hypotheses?
- Check for circular assumptions, impossible premises, missing directions, or a
  weakened notion. A conditional transfer lemma must not be presented as a
  completed application. For suspect definitions, seek meaningful positive and
  negative examples; explain any unresolved non-vacuity question.
- Separate host axioms from object-theory axioms and explicit hypotheses.
  Our audit permits only `propext`, `Classical.choice`, and `Quot.sound` as host
  dependencies. It does not prove consistency of the target theory or establish
  that our formal model describes all of Lean.
- Read a real caller. Check whether names, interfaces, placement, and automation
  make its proof clearer. Look for definitions or helper lemmas to reuse, merge,
  or remove. Refactors should preserve the intended statements and representation
  invariants, not just compile.

For substantive mathematical claims, seek review by someone who did not author
the change, and record what they checked and what remains open. Self-checks and
AI reviews should be labeled as such; neither should be represented as human or
independent review. This guidance does not require a review ceremony for every
local experiment.

## Describe the change

Use a short title such as `feat: ...`, `fix: ...`, `refactor: ...`, or `doc: ...`.
Explain the resulting behavior or theorem, assumptions and limitations, and the
validation actually run. Disclose substantial AI assistance and its role. The
contributor remains responsible for the statement, sources, and maintainability.

Our [standards comparison](docs/quality.md) records what we adopted from CSLib
and cslib-frontier, including the narrowly justified linter exceptions. This project does not yet
claim their full contribution standard or upstream readiness.
