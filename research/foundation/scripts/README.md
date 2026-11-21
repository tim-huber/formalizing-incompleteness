# Research checks

`check.sh` is the package's validation entry point. `audit_all.py` discovers every
`Research/**/*.lean` module independently of the aggregate, builds them, checks
the fixed-core dependency boundary, and checks every local declaration's
transitive host-axiom dependencies. `bootstrap.sh` fetches pinned dependencies and
compiled caches for a first build.

`lake lint` runs the Batteries environment linter driver used by CSLib and
cslib-frontier. The checked aggregate includes every research module. Its
configured `--no-build` argument requires an existing build; run
`lake build --wfail` first when invoking lint separately.

## Compiler-generated naming exceptions

There is no missing-documentation or theorem-shape backlog in `nolints.json`.
Its 14 entries concern seven standard `deriving instance` commands and their
generated helper definitions:

| Module | Derived instances | Names covered |
| --- | --- | ---: |
| `CoreSteps` | `DecidableEq` for `VLevel`, `VExpr`, `VConstant`, `VDefEq` | 8 |
| `FiniteCertificates` | `DecidableEq` for `VObject` | 2 |
| `NativeDeclarationData` | `ToExpr` for `VConstVal`, `VDefVal` | 4 |

Lean 4.35's instance-name generator appends `_research` when the instance's types
come from another project. Mathlib's `defsWithUnderscore` linter then flags both
that name and its generated `decEq` or `toExpr` helper. The deriving syntax does
not accept an explicit instance name. These exceptions retain standard structural
equality and quotation implementations; they are not exceptions for handwritten
API names. Handwritten instances now have explicit names. Declaration equality
uses the existing lossless record encodings, removing two earlier exceptions.

The exact compiler rule is `Lean.Elab.NameGen.mkBaseNameWithSuffix` in the pinned
toolchain's `Lean/Elab/DeclNameGen.lean`. Check this behavior again when upgrading
Lean or Mathlib, and remove exceptions when the mismatch is fixed upstream.
Do not regenerate the inventory to accept new warnings: each addition needs a
specific explanation in the change's review. The driver's `--update` option is
deliberately absent from automated checks.

No documentation, theorem-shape, unused-argument, simp, or instance-correctness
findings are suppressed. New undocumented definitions and omitted aggregate
imports are rejected by the checks.

## Induction integration checks

`KernelChecks.generated_induction_proof` checks an emitted core induction term
against the native proposition `∀ n : Nat, 0 + n = n`.
`KernelChecks.generated_parameterized_induction` checks
`∀ a n : Nat, a + (0 + n) = a + n`. Both successor cases use the induction
hypothesis; the second also tests capture-free handling of the parameter.
These replace the earlier reflexive-equality fixtures and require no linter
exceptions. They test native interpretation of generated terms, not the full
correspondence between the formal object system and Lean's kernel.
