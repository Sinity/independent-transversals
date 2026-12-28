# Five tests for counting independent choices in four rows

Sinity · 28 December 2026 · [Paper](five-tests.pdf) · [Source](five-tests.tex) · [Statement checks](Check.lean)

The question is which five real coefficients work simultaneously on all four-by-four graphs with edges between rows and maximum degree two. A panel of five graphs determines the region and is smallest possible. This is a fixed-size refinement of the counting questions in [Four rows](https://sinity.github.io/math/papers/four-rows.pdf) and [Counting independent transversals](https://sinity.github.io/math/papers/degree-two-or-seven-rows.pdf). The result concerns (1) with its fixed left-hand side. It makes no claim for arbitrary affine inequalities, weights or larger graphs.

## Reproduce the formal proof

From the repository root with its pinned dependencies installed run

```sh
lake env bash lean-five-tests/check.sh
```

The script verifies Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, rebuilds the modules into a fresh temporary directory, prints the statements and checks their axiom reports. The only permitted dependencies are propext, Classical.choice and Quot.sound. The finite inequalities use kernel reduction. To typeset the paper run pdflatex twice on five-tests.tex in this directory.

## Reading the declarations

All names are in the FourRows namespace. [Defs](FourRows/Defs.lean) fixes the statistics. [Model](FourRows/Panel.lean) uses a simple graph on Fin 4 × Fin 4 with decidable adjacency, no edges within rows and degree at most two. A choice is a function from rows to labels. The path starts at the end with smaller row number. A square starts in row zero and takes the smaller of the two adjacent row numbers first. Neither count excludes extra edges. The counts are natural numbers, the subtraction in value and missing is over integers, and Holds uses real coefficients.

| Paper | Formal proof |
|---|---|
| §1, count (3) | [choices_eq](FourRows/Choices.lean), using [Identity](FourRows/Identity.lean) and [Count](FourRows/Count.lean), specialized to four labels |
| §2, paths, triangles, marks and (5) | [link](FourRows/Link.lean), [link_le](FourRows/Bound.lean), [link_pack and core](FourRows/Main.lean) and [four_squares](FourRows/Decide.lean) |
| Row sums, opposite pairs, price table and (4) | row_le, edges_eq, [opposite, price, three, saturated, finish, arith0 and arith](FourRows/Arith.lean), [credit](Check.lean). The table gives bounds, without an assertion of optimality. |
| Lower bound and nonnegative quantities | [bound](FourRows/Main.lean), [missing_nonneg, quantities and coord_nonneg](FourRows/Decide.lean) |
| §3, slack identity and change of coefficients | [decomposition and prescribed](Check.lean) |
| Five labelled examples and the two equivalences | [test and stats0 through stats4](FourRows/Panel.lean), [holds_of_region, region_of_tests, panel and five_decide](FourRows/Decide.lean) |
| Minimality | [fails_here](Check.lean), [query_false, probe_large, probe_fails and five_needed](FourRows/Decide.lean). The last quantifies over arbitrary sets of models, assuming that passing on that set implies passing everywhere for each real query. |

The proof of the counting identity expands indicators. The mark argument is carried out by local link counts. These proofs establish the stated identities and bounds independently of the prose. The comparison of prose and formal statements is an editorial check.

AI systems developed the argument, formal proof and text under Sinity's direction. No human peer review or priority claim.

## A sixth test for weighted choices in four rows

[Weighted paper](six-tests.pdf) · [TeX](six-tests.tex) · [Statement checks](CheckSix.lean)

Run `lake env bash lean-five-tests/six.sh` from the repository root with the same pins. This builds the shared graph proofs and weighted modules and checks 37 axiom reports. Count.lean generalizes the two reindexing sums from integers to an arbitrary additive commutative monoid. The original five-test edition remains available at [ebdccf7](https://github.com/Sinity/independent-transversals/tree/ebdccf704786378179cccacbd4cd02531d181395/lean-five-tests).

* §1. [Six](FourRows/Six.lean) defines Mix with 3n + 2r = 12. Each row has n labels of mass 1/2 forming a cross-row graph of maximum degree two and r labels of mass 1/3 forming r disjoint four-cliques. [Mix](FourRows/Mix.lean) defines the disjoint union. There are no other edges. [Weighted](FourRows/Weighted.lean) defines the product counts. This edition treats these unsplit systems only.
* §2. [WeightedIdentity](FourRows/WeightedIdentity.lean) proves the pointwise expansion and wF_eq. Mix.stars verifies its hypothesis. The six component formulas and Mix.P_eq include the opposite-link calculation. CheckSix proves mixed_difference. [SixTests](FourRows/SixTests.lean) proves Mix.margin and margin_sharp. The equality example has a triangle on rows 012 and a cycle on rows 03213. sixth_fails and test_triangle check the counterexample to P₂ ≥ T.
* §3. [Scan](FourRows/Scan.lean) checks small_fin and scan_all by kernel reduction. [Remainder](FourRows/Remainder.lean) proves the scan covers every saturated graph with a triangle and derives remainder using core from the graph proof. There is no assumption of a computer-generated table.
* §§1, 4. Mix.coord_nonneg, Mix.slack, prescribe_six, toMix_holds and sixCliques_holds give the reduction. panel6 and six_decide give both equivalences for every real coefficient vector. query6_false, probe6_large, probe6_fails and six_needed give minimality for arbitrary testing sets. three_parameters gives the final specialization.
