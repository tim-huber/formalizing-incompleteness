# A sentence this Lean core can’t decide

In this project, 16,515 encodes a one-step proof of “true.” Once proofs have
numbers, a sentence about numbers can say something curious about itself.

> If a number encodes a proof of me, some smaller number encodes a proof that I’m false.

Call that sentence **R**. We used Lean, a proof assistant, to check a theorem
about a mathematical model of its core rules. **If the modeled core is
consistent, it can prove neither R nor its negation.**

You’re allowed to introduce definitions, prove helper lemmas, and build certain
inductive types along the way. The same R works for every finite sequence of
declarations the model allows. *Consistent* means that none of those sequences
lets you prove `False`. Extending the result to every proof accepted by the
standard Lean executable would require a separate theorem.

[Read the definition of R](Research/RosserSentence.lean#L21) ·
[Jump to the independence theorem](Research/RosserSentence.lean#L47)

## Why “some smaller number”?

R counts proofs in an arithmetic theory that reaches exactly the same
conclusions about numbers as the core. Each proof has a numerical code.
A proof you find tomorrow could have a smaller code than one you found today.

**Try proving R.** Suppose you succeed and your proof has number *p*. The
theory can check that *p* really is a proof of R. If the theory is consistent,
there’s no proof of the opposite. To refute R, though, the theory only needs
to check the numbers below *p*. There are finitely many, and each one fails to
encode a proof of the opposite. Now the theory has a counterexample to R, so
it can prove both sides.

**Try proving the opposite.** Say your proof that R is false has number *q*.
By consistency, none of the numbers from 0 through *q* encodes a proof of R.
The theory can check that finite list. What about a number *larger* than *q*?
If it encodes a proof of R, then *q* is already the smaller proof of the
opposite that R promises. That covers every number, so the theory can prove R
as well.

Either proof would break consistency. And there’s a nice twist. Under the
same assumption, **R is true in the ordinary natural numbers**. No number
encodes a proof of R, so no number is a counterexample to what R says.

## Where did 16,515 come from?

Take the rule that lets you conclude “true” (written ⊤) in one step. Its proof
number records both the conclusion and which rule you used.

| Part of the proof | How it gets a number |
| --- | --- |
| The formula ⊤ | Its tag is 2. Pairing that with 0 and adding 1 gives 7. |
| The conclusion containing just ⊤ | The encoding switches on bit 7, giving 2⁷ = 128. |
| The whole proof | The rule contributes 2. Pairing 128 with 2 and adding 1 gives 128² + 128 + 2 + 1 = **16,515**. |

You can hand that number back to the arithmetic proof system used by R. Lean
checks that it really does encode a proof of ⊤. [See the worked proof](Research/RosserSentence.lean#L64).

## How does “me” get into a formula?

Formulas get numbers too. Start with a formula about a number *x*. It says
that every proof of the sentence numbered *x* has a smaller proof of its
negation. A construction called **diagonalization** gives us a sentence R that
arithmetic proves equivalent to that formula applied to **R’s own number**.
We can write down R before making any assumption about consistency.
[Fixed-point proof](Research/RosserSentence.lean#L25) · [Exact meaning in the natural numbers](Research/RosserSentence.lean#L32)

The smaller-proof argument is Rosser’s version of Gödel’s first incompleteness
theorem. This repo connects that argument to the modeled core. It shows that
the core can do the arithmetic the argument needs, including induction. It
also gives a way to check a core proof together with the declarations it uses.
For each arithmetic sentence, Lean proves that some numerical certificate
passes this check exactly when the core can prove its translation.
Craig’s construction then gives us
an arithmetic theory with checkable axioms and exactly the same arithmetic
theorems. Its proofs are the ones R compares.
[Arithmetic base](Research/DerivedArithmeticCore.lean) · [Declaration rules](Research/SafeAdmission.lean) · [Certificate theorem](Research/ExtensionArithmetic.lean#L71) · [Transfer to the core](Research/ExtensionBridge.lean)

## Check it yourself

Install elan, the Lean toolchain manager, then run these commands from the
repository root. The project pins Lean 4.35.0 and its dependencies.
[Get elan](https://github.com/leanprover/elan).

```bash
bash scripts/bootstrap.sh   # first checkout: fetch dependencies and build caches
bash scripts/check.sh       # build the proof, audit its axioms, and lint
```

To see the three statements in your editor, paste this into a fresh Lean file
in the project.

```lean
import Research.RosserSentence

open VibeMath.Research.DerivedArithmeticExtensions

#check truthProofCode
#check rosserSentence_meaning
#check rosserSentence_independent
```

The audit checks that every local proof module contributes to the import tree
of the named result. It also checks that their declarations use only three
axioms of the host Lean system, `propext`, `Classical.choice`, and `Quot.sound`.
[Audit script](scripts/Audit.lean)

## Credits and license

Foundation supplies the arithmetic proof encoding, diagonalization, and
Rosser’s theorem. Lean4Lean supplies the core syntax and typing rules.
[Foundation’s Rosser proof](https://github.com/FormalizedFormalLogic/Foundation/blob/fbcfee52cb4a892087fa978366282a9ebd844f29/Foundation/FirstOrder/Incompleteness/RosserProvability.lean) · [Lean4Lean](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3) · [Vendored revision](vendor/lean4lean/UPSTREAM.json) · [Compatibility patch](patches/lean4lean-v4.35.patch)

This project used AI assistance to develop the model, proofs, and exposition.
[License](LICENSE) · [Attribution](NOTICE)
