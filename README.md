# Avoiding conflicts up to load one half

[Paper (PDF)](paper/local-lemma.pdf) · [Statements: `Check.lean`](Check.lean) · [Proof](LocalLemma/) · [Hexagon 2612.06371](https://hexagonmath.org/2612.06371) · [Diderot](https://projectdiderot.com/papers/cec559a3-7838-461f-a1f8-767fcb824e0f)

Independent random variables X₁, …, Xₙ take values in any spaces, and some pairs of values of different variables are in conflict. Suppose that for almost every value of each variable the probabilities of a conflict with the other variables add up to at most 1/2. Then with probability at least 40⁻ⁿ there is no conflict at all, whatever the distributions are.

The constant 1/2 is the end: above it the probability can be zero, by examples of Szabó and Tardos. If the sums are bounded only on average, the limit is 1/4, by results of Wanless and Wood and of Groenland, Kaiser, Treffers and Wales. For uniform distributions the bound is the counting theorem of [Independent transversals](https://github.com/Sinity/independent-transversals); this project carries it over to all distributions.

## What is verified in Lean 4

All statements are in `Check.lean`, in the terms of Mathlib, without unproved hypotheses. The file prints the axioms (`propext`, `Classical.choice`, `Quot.sound`).

- `local_lemma`: the theorem above.
- `share_iff_prob`: for fixed *n*, a lower bound for the share of independent transversals in all graphs of maximum degree *d* on *n* rows of 2*d* labels is the same as a lower bound for the probability of no conflict.
- `listColourings_uniform`, `listColourings_four`: if every vertex has a list of at least 2*d* colours and each of them occurs in the lists of at most *d* neighbours, there are at least (*d*/20)ⁿ proper colourings from the lists, and at least 2ⁿ⁺¹ for *d* = 2. For *d* ≤ 20 the first bound says no more than existence.
- `rainbowMatchings_uniform`, `rainbowMatchings_two`: in a multigraph of maximum degree at most *D* ≥ 2 with *n* colours, each on at least 4(*D* − 1) edges, there are at least ((*D* − 1)/10)ⁿ matchings with one edge of each colour, and at least 2ⁿ⁺¹ for *D* = 2. Loops are allowed: a loop counts once in the degree of its vertex, and it may belong to a matching if no other edge of the matching contains this vertex. Without loops this is the usual notion of a matching. For the existence of one matching 2*D* edges of each colour are enough (Aharoni, Berger and Meshulam).
- `prob_ge_of_atoms`, `exists_local_lemma_two_pow`, `exists_listColourings_two_mul_pow`: a version for fixed *d*, and two bounds under stronger assumptions. They are not used in the paper and not best possible in general.

Propositions 3 and 6 of the paper (above 1/4 on average, and above 1/2, there can always be a conflict) are `LoadLimits.exists_averageLoad_le` and `LoadLimits.exists_load_eq`. Proposition 2 has a written proof and is not in Lean here. For variables with finitely many values it is proved in Lean in [`lean-free-rows`](https://github.com/Sinity/independent-transversals/tree/master/lean-free-rows) of the project Independent transversals, as the case *m* = *n* of `choose_le_of_average_load`.

## Proof

- `LocalLemma/Sampling.lean`, `Transfer.lean`, `Variables.lean`: fill a table with independent samples, leave a few positions of each row empty, join samples in conflict, and count the independent transversals.
- `LocalLemma/Rows.lean`, `Atoms.lean`, `Corollaries.lean`, `DegreeTwo.lean`: rows of any finite size, the version for fixed *d*, colourings and matchings, and the case *d* = 2.
- `LoadLimits/Half.lean`, `Quarter.lean`: the two constructions in which there is always a conflict.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom report from Check.lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json        # LocalLemmaChallenge.lean against LocalLemmaSolution.lean
```

Lean and Mathlib are pinned at 4.37.1. Lake downloads the project [Independent transversals](https://github.com/Sinity/independent-transversals), which supplies the counting theorems. Compiling that project is most of the work: some of its finite checks need up to about 8 GiB of memory. After that the files of this repository take less than a minute and 1.5 GB. We built them on our own machine, with that project compiled beforehand from the pinned commit. Further checks accepted the four main theorems `local_lemma`, `share_iff_prob`, `listColourings_uniform` and `rainbowMatchings_uniform`, as stated in [`LocalLemmaChallenge.lean`](LocalLemmaChallenge.lean) and proved in [`LocalLemmaSolution.lean`](LocalLemmaSolution.lean). Comparator compared the statements with `LocalLemmaChallenge.lean` and checked the proofs with Lean's own kernel. The independent checkers NanoDa and con-ron checked the exported proofs. Only the three standard axioms occur. All of this ran on our own machine. The other seven statements of `Check.lean` were checked by Lean's own kernel only.

`python3 paper/figures.py` draws the figures and checks the examples of the paper in small cases. To build the paper, run `pdflatex local-lemma.tex` twice in `paper/`.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
