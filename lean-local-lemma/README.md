# Avoiding conflicts up to load one half

The paper with this title is now part of [*Independent choices with load one half*](../paper/half-load.pdf). The new paper has the constant 9.42 in place of 18, proved in [`lean-half-load`](../lean-half-load/). It still uses this folder. The numbers below are those of the earlier paper.

[Paper (PDF)](../paper/local-lemma.pdf) · [Statements](CheckEighteen.lean) · [Proof](LocalLemma/) · [Hexagon 2612.06371](https://hexagonmath.org/2612.06371) · [Diderot](https://projectdiderot.com/papers/a4c50544-976c-4ceb-b4eb-2057cb909561) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000039&version=1) (constants of version 4)

Independent random variables X₁, …, Xₙ take values in any spaces, and some pairs of values of different variables are in conflict. Suppose that for almost every value of each variable the probabilities of a conflict with the other variables add up to at most 1/2. Then with probability at least 18⁻ⁿ there is no conflict at all, whatever the distributions are. This theorem and its consequences with 18⁻ⁿ, (*d*/9)ⁿ and (2(*D* − 1)/9)ⁿ are verified in Lean completely (`CheckEighteen.lean`, using `CheckNine.uniform_count` in the main project), and accepted by Comparator with Lean's kernel and NanoDa.

The constant 1/2 is the end: above it the probability can be zero, by examples of Szabó and Tardos. If the sums are bounded only on average, the limit is 1/4, by results of Wanless and Wood and of Groenland, Kaiser, Treffers and Wales. For uniform distributions the bound is the counting theorem of [Independent transversals](../); this paper carries it over to all distributions and improves its constant from *d*/10 to *d*/9.

The paper also contains results with written proofs that are not in Lean: at least (√e/2)ⁿ > 0.82ⁿ if the average loads are at most 1/4 (Proposition 2′); a bound for systems in which each value has conflicts with one other variable, with the best possible base for loads 1/*k*, *k* ≥ 3 an integer (Theorem 9); and examples and a version for subspaces that show which hypotheses matter (Section 7). The programs behind the tables are in [`computations`](../computations/local-lemma/).

## What is verified in Lean 4

All statements are in `CheckEighteen.lean`, `CheckTwenty.lean`, `Check.lean` and `CheckAverage.lean`, in the terms of Mathlib, without unproved hypotheses. The files print the axioms (`propext`, `Classical.choice`, `Quot.sound`).

In [`CheckEighteen.lean`](CheckEighteen.lean), with 18, *d*/9 and 2(*D* − 1)/9, the constants of version 7 of the paper:

- `CheckEighteen.local_lemma`: Theorem 1 with 18⁻ⁿ.
- `CheckEighteen.listColourings_uniform`: Theorem 7 with (*d*/9)ⁿ proper colourings.
- `CheckEighteen.rainbowMatchings_uniform`: Theorem 8 with (2(*D* − 1)/9)ⁿ rainbow matchings.
- `CheckEighteen.uniform_choices`, `CheckEighteen.listColourings`: for uniform choices from finite sets *V*ᵢ at least ∏ |*V*ᵢ|/18 choices without a conflict, and at least ∏ |*L*(*v*)|/18 proper colourings from lists of any sizes (Section 5).

In [`CheckTwenty.lean`](CheckTwenty.lean), with 20, *d*/10 and (*D* − 1)/5, the constants of versions 5 and 6 of the paper:

- `CheckTwenty.local_lemma`: the theorem above, with 20⁻ⁿ (Theorem 1; the paper has 18⁻ⁿ).
- `CheckTwenty.few_variables`: for at most seven variables the probability is at least 2¹⁻ⁿ (Corollary 5′). That this is best possible is not stated there.
- `CheckTwenty.listColourings_uniform`: at least (*d*/10)ⁿ proper colourings, if every list has at least 2*d* colours and each of them occurs in the lists of at most *d* neighbours (Theorem 7; the paper has *d*/9).
- `CheckTwenty.rainbowMatchings_uniform`: at least ((*D* − 1)/5)ⁿ matchings with one edge of each of the *n* colours, in a multigraph of maximum degree at most *D* ≥ 2 with at least 4(*D* − 1) edges of each colour (Theorem 8; the paper has 2(*D* − 1)/9).
- `CheckTwenty.uniform_choices`, `CheckTwenty.listColourings`: for uniform choices from finite sets *V*ᵢ at least ∏ |*V*ᵢ|/20 choices without a conflict, and at least ∏ |*L*(*v*)|/20 proper colourings from lists of any sizes, if for each colour in the list of a vertex the sum of 1/|*L*(*w*)| over the neighbours *w* with this colour is at most 1/2 (Section 5; the paper has 18).

In `Check.lean`, with the constants of version 4 of the paper, and other results:

- `local_lemma`: Theorem 1 with 40⁻ⁿ.
- `share_iff_prob`: for fixed *n*, a lower bound for the share of independent transversals in all graphs of maximum degree *d* on *n* rows of 2*d* labels is the same as a lower bound for the probability of no conflict.
- `listColourings_uniform`, `listColourings_four`: if every vertex has a list of at least 2*d* colours and each of them occurs in the lists of at most *d* neighbours, there are at least (*d*/20)ⁿ proper colourings from the lists, and at least 2ⁿ⁺¹ for *d* = 2. For *d* ≤ 20 the first bound says no more than existence.
- `rainbowMatchings_uniform`, `rainbowMatchings_two`: in a multigraph of maximum degree at most *D* ≥ 2 with *n* colours, each on at least 4(*D* − 1) edges, there are at least ((*D* − 1)/10)ⁿ matchings with one edge of each colour, and at least 2ⁿ⁺¹ for *D* = 2. Loops are allowed: a loop counts once in the degree of its vertex, and it may belong to a matching if no other edge of the matching contains this vertex. Without loops this is the usual notion of a matching. For the existence of one matching 2*D* edges of each colour are enough (Aharoni, Berger and Meshulam).
- `prob_ge_of_atoms`, `exists_local_lemma_two_pow`, `exists_listColourings_two_mul_pow`: a version for fixed *d*, and two bounds under stronger assumptions. They are not used in the paper and not best possible in general.

Propositions 3 and 6 of the paper (above 1/4 on average, and above 1/2, there can always be a conflict) are `LoadLimits.exists_averageLoad_le` and `LoadLimits.exists_load_eq`. Proposition 2 is `average_local_lemma` in [`CheckAverage.lean`](CheckAverage.lean): if the mean load of every variable is at most 1/4, there is no conflict with probability at least 2¹⁻ⁿ, for variables with values in any measurable spaces. `average_local_lemma'` states the hypothesis with the probabilities of the conflicts. For variables with finitely many values it is also the case *m* = *n* of `choose_le_of_average_load` in [`lean-free-rows`](../lean-free-rows/).

## Proof

- `LocalLemma/Sampling.lean`, `Transfer.lean`, `Variables.lean`: fill a table with independent samples, leave a few positions of each row empty, join samples in conflict, and count the independent transversals.
- `LocalLemma/Rows.lean`, `Atoms.lean`, `Corollaries.lean`, `DegreeTwo.lean`: rows of any finite size, the version for fixed *d*, colourings and matchings, and the case *d* = 2.
- `LocalLemma/Average.lean`: Proposition 2, by adding one variable after another.
- `ConstantEighteen.lean`, `CheckEighteen.lean`: the constants 18, *d*/9 and 2(*D* − 1)/9, using `ConstantNine.uniform_count` from the main project.
- `ConstantTwenty.lean`, `UniformChoices.lean`: the constants 20, *d*/10 and (*D* − 1)/5, with the count (*d*/10)ⁿ from `ConstantTen` in the main project and the counts for at most seven rows from `lean-few-rows`.
- `LoadLimits/Half.lean`, `Quarter.lean`: the two constructions in which there is always a conflict.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom report from Check.lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json        # LocalLemmaChallenge.lean against LocalLemmaSolution.lean
lake comparator --config comparator-average.json  # AverageChallenge.lean against CheckAverage.lean
lake comparator --config comparator-twenty.json   # TwentyChallenge.lean against CheckTwenty.lean
lake comparator --config comparator-eighteen.json # EighteenChallenge.lean against CheckEighteen.lean
```

Lean and Mathlib are pinned at 4.37.1. The counting theorems come from the main project of this repository, which Lake builds first. That is most of the work: some of its finite checks need up to about 8 GiB of memory. After that the files of this folder take about a minute and 2.1 GB. Further checks accepted the four main theorems `local_lemma`, `share_iff_prob`, `listColourings_uniform` and `rainbowMatchings_uniform`, as stated in [`LocalLemmaChallenge.lean`](LocalLemmaChallenge.lean) and proved in [`LocalLemmaSolution.lean`](LocalLemmaSolution.lean). Comparator compared the statements with `LocalLemmaChallenge.lean` and checked the proofs with Lean's own kernel. The independent checker NanoDa checked the exported proofs, which took about 14 minutes and 4.1 GB with everything before it. Another one, con-ron, accepted them in the repository this paper had before; it has not been run here. Only the three standard axioms occur. All of this ran on our own machine. The other seven statements of `Check.lean` (`CorollariesChallenge.lean`, `comparator-corollaries.json`) were also accepted by Comparator with Lean's own kernel and NanoDa. For the two theorems in `CheckAverage.lean` Comparator compared the statements with [`AverageChallenge.lean`](AverageChallenge.lean) and checked the proofs with Lean's own kernel and with NanoDa. For the six statements of `CheckTwenty.lean` it compared them with [`TwentyChallenge.lean`](TwentyChallenge.lean) and checked the proofs with the same two kernels (20 minutes, 5.1 GiB). For the five statements of `CheckEighteen.lean` it compared them with [`EighteenChallenge.lean`](EighteenChallenge.lean) and checked the proofs with the same two kernels (`comparator-eighteen.json`).

`python3 paper/local-lemma/figures.py` draws the figures and checks the examples of the paper in small cases. To build the paper, run `pdflatex local-lemma.tex` twice in `paper/`.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

Licence: see [NOTICE](../NOTICE).
