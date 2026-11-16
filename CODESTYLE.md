# Lean style

Prefer the representation that makes the mathematics and its uses easiest to
inspect. Concision helps when it removes repetition, not when it hides the main
argument. Follow nearby code when an incidental difference is not worth a rewrite.

- **Reuse:** search upstream and local APIs first. Put genuinely shared facts in
  the lowest appropriate module. Keep fixed-core construction independent of the
  declaration-history machinery; the check script enforces that boundary.
- **Interfaces:** use structures with meaningful fields for mathematical
  contracts. Explain each field's role. Keep explicit encodings visible in their
  definitions and document what their natural-number codes represent.
- **Definitions:** prefer direct terms when practical, so computational content
  is visible. Use tactic mode when it makes the definition clearer.
- **Proofs:** keep the mathematical steps recognizable. Use automation for
  routine work, and prefer `simp only` in intermediate steps when later reasoning
  depends on the resulting shape. Do not shorten proofs at the cost of brittle
  unfolding or excessive compilation time.
- **Names:** use `UpperCamelCase` for types and structures, `lowerCamelCase` for
  ordinary definitions, and `snake_case` for theorems. Predicates may follow
  established Mathlib conventions. Give tactic syntax an explicit declaration
  name; its user-facing spelling can still contain underscores.
- **Documentation:** add a module overview and docstrings for public definitions,
  structure fields, tactics, and principal theorems. Explain mathematical meaning,
  hypotheses, and encoding choices. A restatement of the identifier is not useful
  documentation. Keep project status and review history in Markdown.
- **Imports and scope:** import specific dependencies in ordinary modules; reserve
  aggregate imports for entry points. Scope notation and open namespaces narrowly
  where practical. Regenerate aggregate files with `scripts/check_imports.py`.
- **Proof integrity:** no `sorry`, `admit`, or new host axioms in checked results.
  Do not use trusted evaluation to bypass the axiom audit. Object-theory axiom
  manifests are data and must remain explicit and separately justified.
- **Exceptions:** explain a necessary linter exception at its declaration or in
  the [linter-exception notes](research/foundation/scripts/README.md). Never disable a
  linter globally just to make a new warning disappear.

Use two spaces for Lean indentation and a final newline. Prefer lines short
enough to read in a review (roughly 100 characters). Give explicit names to
handwritten instances. Retain standard deriving handlers for generated instances;
do not replace structural equality with a slower encoding-based comparison merely
to control a generated name.
