# Counting independent transversals with three helpers

A graph on *n* ≥ 1 rows of 2*d* labels, *d* ≥ 1, in which every label has at most *d* neighbours. This project proves both results of [the paper](../paper/helper-bounds.pdf) for the constant 4.71, from the graph to the count.

- `HelperBounds.closed_count` (Theorem 1): a nonempty family of independent transversals that is closed under legal changes in one row has more than (*d*/4.71)<sup>*n*</sup> members. Every component under such changes is an example.
- `HelperBounds.uniform_count` (Corollary 2): there are more than (*d*/4.71)<sup>*n*</sup> independent transversals.

Both are stated in [`CheckHelperBounds.lean`](CheckHelperBounds.lean) in the terms of Mathlib, without definitions of our own. Edges inside a row are allowed and count in the degree, but do not affect independence. If only the neighbours in other rows number at most *d*, delete the edges inside rows first. The conjecture 2*d*<sup>*n*</sup> is not proved here. Corollary 3 of the paper, for weights, is a written proof and is not formalized.

## Files

- `Helpers`, the start: `Chain`, `Deadline` (Lemma 5), `Rank` (Lemma 6), `Heavy`, `Fail`, `Schedule`, `Start` (Proposition 4).
- `Helpers`, three helpers: `Layers`, `Tree`, `Drop`, `RootA` to `RootE` (Proposition 7).
- `Helpers`, two helpers and the count: `Pair` (Lemmas 8 and 9), `Bridge`, `Count`, `Main`.
- `Integral`: the row prices for two helpers, the certified levels, the integral and the constant. `Table` and `Polys` contain generated data. Lean does not trust them: its kernel checks every inequality.
- `HelpersReport.lean` prints the axioms of the intermediate results.
- [`HelperBoundsChallenge.lean`](HelperBoundsChallenge.lean): the two statements without proofs, for Comparator. This is the only file with `sorry`.

The potentials, the three-set inequality and the scalar inequality for two blockers come from `MoreTransversals` in the main project, which Lake uses as a package.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom reports
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json
```

Lean and Mathlib are pinned at 4.37.1. Only `propext`, `Classical.choice` and `Quot.sound` are used, with no added axiom and no `native_decide`. After Mathlib and the main project, the files of this folder take about four minutes on one core.

Comparator, in its sandbox, rebuilt the project. It found both theorems equal to the statements in `HelperBoundsChallenge.lean`, and NanoDa and Lean's own kernel accepted the proofs. The session that wrote the proof ran these checks. A separate AI session then rebuilt the project from source, repeated the NanoDa check, compared both statements with the paper and read the written proof. Comparator needs the parent project inside its sandbox, so for that run it was copied into this folder.

## Contributions

Sinity directed the project. AI agents, Anthropic Claude and OpenAI Codex, found the arguments. Anthropic Claude agents wrote the Lean proof and the paper, in two sessions: one for the row prices, the levels and the integral, one for the graph argument and the count. No person has reviewed the proofs or the statements.

Licence: see [NOTICE](../NOTICE).
