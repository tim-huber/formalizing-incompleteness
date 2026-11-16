import Foundation.FirstOrder.Incompleteness.RosserProvability
import Foundation.FirstOrder.Incompleteness.Definability

/-!
# Applications of the published Foundation development

Saitou and Noguchi, "Mechanizing Gödel's Incompleteness Theorems and
Provability Logic" (2026), https://arxiv.org/abs/2609.13780 .
The paper records its source at the `v1` tag; this client instead pins the
later revision in lakefile.toml, which provides the r.e. Gödel–Rosser API.

This is an application of an existing theorem, NOT a new proof of Gödel's
theorem and NOT yet an instantiation with Lean's own formal theory.

The three bracketed hypotheses mean:
* `[T.RE]`: T's axioms are recursively enumerable;
* `[𝗜𝚺₁ ⪯ T]`: T proves the required arithmetic;
* `[Consistent T]`: T does not prove a contradiction.

The missing Lean-specific work is to construct the arithmetic consequences
of a precise Lean theory and PROVE these properties (with consistency kept
conditional), plus the correspondence with Lean provability.

Build from this directory: `lake build --wfail`.
On a fresh checkout, first run `lake update` (including Mathlib's cache hook),
then retrieve Foundation's cache with:
`LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100
  --repo FormalizedFormalLogic/Foundation --package Foundation`.

Related published work:
* Mario Carneiro, "Lean4Lean: Verifying a Typechecker for Lean, in Lean":
  https://arxiv.org/abs/2403.14064 . Supplies a candidate formal description
  of the target logic. A locally patched, pinned copy is a dependency here.
* Andrei Popescu and Dmitriy Traytel, "Distilling the Requirements of Gödel's
  Incompleteness Theorems with a Proof Assistant", JAR 65 (2021), 1027–1070:
  https://doi.org/10.1007/s10817-021-09599-8 . An Isabelle formalization and
  methodological reference for separating abstract requirements from instances;
  it cannot be imported as a Lean module.
-/

open scoped FFL.FirstOrder.Arithmetic
open FFL.Entailment
open FFL.FirstOrder
open FFL.FirstOrder.Arithmetic

namespace VibeMath.Research

/-- Reuse the upstream consistency-only incompleteness theorem. -/
theorem incompleteness_from_published_work
    (T : ArithmeticTheory) [T.RE] [𝗜𝚺₁ ⪯ T] [Consistent T] :
    Incomplete T :=
  incomplete_GR_of_RE T

/-- A concrete application: Peano arithmetic is incomplete.
Foundation proves its hypotheses, including consistency via the natural-number
model in Lean. This is about PA, not a proof of Lean's own consistency. -/
theorem peano_arithmetic_incomplete : Incomplete 𝗣𝗔 :=
  incomplete_GR_of_RE 𝗣𝗔

#print axioms incompleteness_from_published_work
#print axioms peano_arithmetic_incomplete

end VibeMath.Research
