# Six tests decide weighted choices in four rows

Sinity · 28 December 2026 · [Paper](six-tests.pdf) · [TeX](six-tests.tex) · [Finite checks](check.py)

Four rows of labels have total mass two each. Labels of mass 1/2 form a graph of maximum degree two between the rows, and labels of mass 1/3 form disjoint four-cliques. The paper determines which linear corrections in six statistics can be added to the lower bound for the mass of independent choices of one label per row. Six systems test every such inequality, and no smaller collection does. Without cliques five tests decide the five remaining coefficients. Both theorems follow from one bound with an additional margin of 5/24 when both kinds of labels occur. The results concern this class only. They make no claim for other masses or larger graphs.

This paper replaces two earlier ones, which stay available:

| Earlier paper | Now |
|---|---|
| *Five tests for counting independent choices in four rows*, [PDF](five-tests.pdf), [source](five-tests.tex), [first release](https://github.com/Sinity/independent-transversals/tree/ebdccf704786378179cccacbd4cd02531d181395/lean-five-tests) | Theorem 1.2 |
| *A sixth test for weighted choices in four rows*, [PDF](https://github.com/Sinity/independent-transversals/blob/98311fdd44b7761c3bca377e0a40574a9ba3c67b/lean-five-tests/six-tests.pdf) | Theorems 1.1, 1.3 and 1.4 |

New in the merged paper are one formula for the three types of systems, a proof by hand for the case with a triangle, and the cases of equality.

## What Lean proves

Section 8 of the paper lists the declarations. All names are in the `FourRows` namespace.

- Theorems 1.1, 1.2 and 1.4, inequality (3) of Theorem 1.3, and equality in (3) for the six cliques and for both graphs.
- For equality with three cliques: it means 8 edges and *D* = 14 (`Mix.margin_eq_iff` in [Equality](Equality.lean)).
- Splitting labels changes none of the counts (`Mix.split`, `Mix.margin_split` in [Split](FourRows/Split.lean)).

**Written proof only:** that no third graph gives equality, and the cases of equality after splitting labels. [check.py](check.py) runs through all 63,358 labelled graphs with two labels of mass 1/2 per row and finds no other case. It is not part of the proof.

A separate AI session of the same model family read the paper, replayed the Lean proofs from source and enumerated the graphs with a program of its own. It found a false step in the written proof of the equality case, which is repaired here. There was no human peer review, and we make no claim of priority.

## Reproduce

From the repository root with its pinned dependencies installed run

```sh
lake env bash lean-five-tests/six.sh     # all results of the paper, 41 axiom reports
lake env bash lean-five-tests/check.sh   # Theorem 1.2 alone
python3 lean-five-tests/check.py         # finite checks, standard library only
```

The scripts verify Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, rebuild the modules into a fresh temporary directory, print the statements and check their axiom reports. The only permitted dependencies are propext, Classical.choice and Quot.sound. The finite inequalities use kernel reduction. To typeset the paper run pdflatex three times on six-tests.tex in this directory.

The next two sections describe the Lean files by the section numbers of the two **earlier** papers.

## Declarations for the paper on five tests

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

## Declarations for the paper on a sixth test

[Statement checks](CheckSix.lean). Count.lean generalizes the two reindexing sums from integers to an arbitrary additive commutative monoid.

* §1. [Six](FourRows/Six.lean) defines Mix with 3n + 2r = 12. Each row has n labels of mass 1/2 forming a cross-row graph of maximum degree two and r labels of mass 1/3 forming r disjoint four-cliques. [Mix](FourRows/Mix.lean) defines the disjoint union. There are no other edges. [Weighted](FourRows/Weighted.lean) defines the product counts. This edition treats these unsplit systems only.
* §2. [WeightedIdentity](FourRows/WeightedIdentity.lean) proves the pointwise expansion and wF_eq. Mix.stars verifies its hypothesis. The six component formulas and Mix.P_eq include the opposite-link calculation. CheckSix proves mixed_difference. [SixTests](FourRows/SixTests.lean) proves Mix.margin and margin_sharp. The equality example has a triangle on rows 012 and a cycle on rows 03213. sixth_fails and test_triangle check the counterexample to P₂ ≥ T.
* §3. [Scan](FourRows/Scan.lean) checks small_fin and scan_all by kernel reduction. [Remainder](FourRows/Remainder.lean) proves the scan covers every saturated graph with a triangle and derives remainder using core from the graph proof. There is no assumption of a computer-generated table.
* §§1, 4. Mix.coord_nonneg, Mix.slack, prescribe_six, toMix_holds and sixCliques_holds give the reduction. panel6 and six_decide give both equivalences for every real coefficient vector. query6_false, probe6_large, probe6_fails and six_needed give minimality for arbitrary testing sets. three_parameters gives the final specialization.
