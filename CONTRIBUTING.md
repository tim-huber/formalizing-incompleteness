# Contributing

The public result is [Research/RosserSentence.lean](Research/RosserSentence.lean).
It concerns every finite declaration history of the specified core, under the
consistency assumption in `DerivedArithmeticExtensions.Consistent`. If you
change a rule or an encoding, explain what changes for that theorem and for
the worked proof number in the README.

Run `bash scripts/bootstrap.sh` on first checkout and `bash scripts/check.sh`
before submitting a change. The latter builds with warnings as errors, audits
every local proof declaration for its transitive axiom dependencies, and runs
the Batteries linters. The definitions, theorems, and proof-number example
must check without placeholders or additional host axioms.

New supporting modules go under `Research/` and must be imported through the
proof that uses them. The existing [linter exceptions](scripts/nolints.json)
cover compiler-generated names for structural equality and syntax quotation in
`CoreSteps`, `FiniteCertificates`, and `NativeDeclarationData`. Keep the pinned
Lake manifest and vendored license notices with the source.
