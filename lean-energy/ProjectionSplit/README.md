# A coupling in two halves

This is Lemma 4.3 of [*One law for every projection of an independent transversal*](../../paper/one-law.pdf), and Lemma 3 of the [earlier paper](../../paper/projection-laws.pdf) with this title. The formal result is [`ProjectionSplit.split_pair`](Split.lean). It uses the existing finite Markov chain theorem [`DenseLinks.exists_stationary`](../../DenseLinks/Stationary.lean).

Take two finite nonempty sets with strictly positive probabilities. Each label is compatible with at least half the probability in the opposite row. Each side designates a set of probability at most one half, free of conflicts across this link. The theorem supplies two nonnegative measures of mass one half on compatible pairs. Their sum has the prescribed marginals. On each designated strip only its own measure can contribute, and there it factors as the given marginal restricted to the strip times a single probability on the other side. The integral of the density of the sum against either measure is at most one.

All arrays in Lean are **masses**. In the paper's notation, `μ, ν` here are the probabilities $\alpha,\beta$, and Lean's `g, h, a, b` are the paper's densities multiplied by their respective reference probabilities. The predicate `ok` means compatible. Only the first type needs an explicit nonempty instance because the second probability sums to one. The two sets may be empty.

From this directory, with Lean 4.37.1 and the Mathlib revision in [the parent manifest](../lake-manifest.json), run

```sh
(cd .. && lake exe cache get)
bash check.sh
```

The check compiles the two files afresh and audits the axiom lists of all six theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The selection of candidate labels, assembly on many rows, conditional bound, rank proof and sharpness argument are written proofs. No external kernel check is claimed.

AI systems developed and checked this proof under Sinity's direction. There has been no independent human review. Code is licensed under Apache 2.0 and prose under CC BY 4.0.
