# A Sentence This Lean Core Cannot Decide

> For every proof of this sentence, there is a proof of its negation with a smaller code number.

Call that sentence **R**. This repository defines R as a formula about natural
numbers. Lean checks a theorem about a modeled Lean core: **if the core is
consistent, it can prove neither R nor its negation**, even when a proof
introduces new definitions, theorems, or inductive types under the model's
supported rules. Here, consistency means that no such finite history produces
a proof of falsehood. The same R works across all those histories.

The sentence itself is defined without assuming consistency.
[Definition of R](Research/RosserSentence.lean#L21) ·
[What R says](Research/RosserSentence.lean#L32) ·
[Independence proof](Research/RosserSentence.lean#L47)

## How can a number be a proof?

Start with the one-step proof of **⊤**, the proposition “true.” Here are the
actual numbers in the arithmetic proof encoding used by R:

| What is encoded | How the code is built | Code |
| --- | --- | ---: |
| The formula ⊤ | Pair its formula tag 2 with 0, then add 1 | 7 |
| The set containing just ⊤ | Set bit 7, giving 2⁷ | 128 |
| The proof “conclude ⊤ by the truth rule” | Pair 128 with the rule data `pair(1, 0) = 2`, then add 1 | 16,515 |

For these pairs the first entry is the larger one, so the pairing function is
`pair(a, b) = a² + a + b`. The last line is 128² + 128 + 2 + 1.
Lean checks that 16,515 is a proof of ⊤ in this encoding. “Smaller” in R
compares numbers like this, regardless of when a proof was discovered.
[Check the example in Lean](Research/RosserSentence.lean#L64)

## How does R refer to itself?

A formula has a code too. Start with the property of a number *x* that says
“every proof of the sentence coded by *x* has a smaller proof of its negation.”
The diagonal construction produces a sentence R for which arithmetic proves
that R is equivalent to this property applied to **R's own code**. That
equivalence is what the quote at the top means.

The proofs R counts are first-order arithmetic derivations. The project forms
an arithmetic theory from exactly the arithmetic statements the modeled core
proves, then uses an equivalent presentation with effectively checkable axioms
(the Craig construction). The two presentations prove the same arithmetic
sentences. This is how a formula that compares numbers tells us something about
closed proof terms in the core.

## Why can neither side win?

Suppose the arithmetic theory is consistent.

- If it proved R with code *p*, it could check that *p* is a proof. Consistency
  means there is no proof of ¬R, so every code below *p* fails that check.
  Arithmetic can verify this finite list. It would therefore prove ¬R as well.
- If it proved ¬R with code *q*, consistency means there is no proof of R with
  code at most *q*. Arithmetic can verify that finite list too. For every
  larger candidate code, *q* itself is already a smaller proof of ¬R. Those
  two facts establish exactly what R says, so the theory would also prove R.

Both possibilities contradict consistency. The [transfer theorem](Research/Transfer.lean)
connects arithmetic provability back to the modeled core, including its negation.
The Rosser argument comes from [Foundation](https://github.com/FormalizedFormalLogic/Foundation/blob/fbcfee52cb4a892087fa978366282a9ebd844f29/Foundation/FirstOrder/Incompleteness/RosserProvability.lean).

## What counts as a proof?

Lean checks this result *about* a formal system described in Lean. Inside the
modeled system, a proof is a closed term with the required type after a finite
history of permitted declarations. A history can add checked definitions,
opaque theorems, quotients, and the inductive declarations covered by the
model. The result ranges over every such history, including the empty one.
It makes no claim about all proofs accepted by the standard Lean executable.
[Provability](Research/ExtensionArithmetic.lean) · [Declaration rules](Research/SafeAdmission.lean)

The arithmetic starts in a concrete finite environment. The core derives the
arithmetic facts needed by the Rosser argument there, including induction.
Numerical certificates capture exactly which arithmetic translations have
proofs in a supported history. The bridge uses those facts to apply
Foundation’s Gödel–Rosser theorem to the core’s arithmetic consequences.
[Arithmetic base](Research/DerivedArithmeticCore.lean) ·
[Certificate theorem](Research/ExtensionArithmetic.lean#L71) ·
[Extension bridge](Research/ExtensionBridge.lean)

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run these commands
from the repository root. The project pins Lean 4.35.0 and its library revisions.

```bash
bash scripts/bootstrap.sh   # first checkout: fetch dependencies and compiled caches
bash scripts/check.sh       # build the proof, audit its axioms, and lint
```

To build just the named result, run `lake build --wfail Research.RosserSentence`.
In the Lean editor, `import Research.RosserSentence` and
`#check VibeMath.Research.DerivedArithmeticExtensions.rosserSentence_independent`
show its full statement. The [audit](scripts/Audit.lean) checks that every local
proof module is imported by the named result and that the declarations depend
only on the allowed host axioms: `propext`, `Classical.choice`, and `Quot.sound`.

## Sources and license

[Foundation](https://github.com/FormalizedFormalLogic/Foundation/tree/fbcfee52cb4a892087fa978366282a9ebd844f29)
supplies the arithmetic proof encoding, diagonalization, and Rosser theorem.
[Lean4Lean](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3)
supplies the core syntax and typing relation. The vendored copy has a
[provenance record](vendor/lean4lean/UPSTREAM.json) and a
[compatibility patch](patches/lean4lean-v4.35.patch).
This project used AI assistance to develop the model, proofs, and exposition.
See [LICENSE](LICENSE) and [NOTICE](NOTICE) for licensing and attribution.
