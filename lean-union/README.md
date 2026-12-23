# Independent transversals under a union condition, in Lean

Lean 4 proofs for the paper *Independent transversals under a union condition* ([PDF](../paper/union-transversals.pdf)). This is a Lake project of its own, separate from the project in the main folder and from [`lean-three-rows`](../lean-three-rows/), which contains the case *n* = 3. It uses Lean and Mathlib 4.37.1.

There are *n* rows of labels and conflicts between labels of different rows. An independent transversal is a choice of one label from every row without a conflict. The *union condition* says that for every two labels *x*, *y* in conflict, the labels in conflict with *x* or with *y* have total weight at most 1 (or that there are at most *r* of them, if every row has *r* labels).

## Statements

The files `Check….lean` contain the statements, written with Mathlib definitions only, and print the axioms they use. Theorems 1.2, 5.2, 5.3 and 5.4 assume the union condition; in 1.2 and in Section 5 every row has *r* labels. In the bounds, *L* = log(1/*c*). A *partial transversal* is a set of labels without conflicts that has at most one label in every row.

Theorems 6.2 and 6.3 are about rows of different sizes. Their condition (6.1) says that for every two labels *x*, *y* in conflict, at most min(*s*, *t*) labels are in conflict with *x* or with *y*, where *s* and *t* are the sizes of the rows of *x* and *y*.

| In the paper | File | Lean name | Statement |
|---|---|---|---|
| Theorem 1.2, *n* = 4, the bound | [`CheckFourRows`](CheckFourRows.lean) | `four_rows` | At least 3*r*⁴/32 independent transversals. |
| the same, weighted | | `four_weighted_rows` | Independent choices have no conflict with probability at least 3/32. Labels of weight 0 are allowed. |
| Theorem 1.2, *n* = 4, equality | | `four_rows_equality` | Let *r* ≥ 1. There are exactly 3*r*⁴/32 independent transversals if and only if every label is in conflict with exactly *r*/4 labels of each other row, and conflict is transitive between different rows. |
| the same, weighted | | `four_weighted_rows_equality` | The probability is exactly 3/32 if and only if every label of positive weight has conflicts of weight 1/4 in each other row, and conflict is transitive between labels of positive weight in different rows. |
| Theorem 2.1 | [`CheckPieces`](CheckPieces.lean) | `factorial_div_pow_le_sum_no_conflict` | If conflicts occur only inside pieces of weight at most 1, independent choices have no conflict with probability at least *n*!/*n*<sup>*n*</sup>. |
| the same, counted | | `pow_mul_factorial_div_pow_le_card` | At least *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> independent transversals for pieces of at most *r* labels. |
| the case of *n* pieces | | `factorial_div_pow_le_permanent` | Van der Waerden's bound for permanents. `factorial_div_pow_mul_prod_le_permanent` and `factorial_div_pow_mul_prod_le_sum_injective` are forms with weights. |
| Theorem 5.2 | [`CheckShortRows`](CheckShortRows.lean) | `union_condition` | Let 0 < *c* ≤ 1. If *h* rows contain a label with more than (1 − *c*)*r* conflicts, there are at least (*cr*/(50(7 + 2*L*)))<sup>*n*−*h*</sup> (*cr*/(3000*n*(1 + log *n* + *L*)))<sup>*h*</sup> independent transversals. |
| Theorem 5.3 | | `union_condition_no_cap` | At least 0.98 (*r*/(12*n*(1 + log *n*)))<sup>*n*</sup> independent transversals. |
| Theorem 5.4 | | `union_condition_partial` | Let 0 < ε ≤ 1. With *k* = (12/ε)(1 + log(1/ε)) ≤ *r*, at least 0.98 (*r*/*k*)<sup>(1−ε)*n*</sup> partial transversals that miss at most ε*n* rows. |
| Theorem 6.1 | [`CheckPrescribed`](CheckPrescribed.lean) | `prescribed_partial` | Let the labels have weights *p* ≥ 0 with sum at most 1 in every row, and let the labels in conflict with *x* or with *y* have total weight at most 1 for all *x*, *y* in conflict with positive weights. Then some random partial transversal contains every label *v* with probability exactly *p*(*v*). |
| | | `prescribed` | If moreover the weights have sum 1 in every row, it is a random independent transversal. |
| | | `uniform` | Under the union condition with rows of *r* > 0 labels, some random independent transversal is uniform in every row. |
| Theorem 6.2 (a) | | `half` | Under (6.1) some random partial transversal contains every label with probability 1/(2*s*), where *s* is the size of its row. |
| Theorem 6.2 (b) | | `avoiding` | Assume (6.1) and that no row is empty. If the shares of a set *C* of labels in the rows have sum less than 1, some independent transversal contains no label of *C*. |
| Theorem 6.3 | | `small_rows` | Assume (6.1) and that no row is empty. If every label outside the largest rows has at most one conflict, some random independent transversal is uniform in every row. |
| Corollary 6.4 | | `few_conflicts` | Let *k* be 1 or 2, and let no row be empty. If every label in a row of *s* labels has at most *k* and at most *s* − *k* conflicts, some random independent transversal is uniform in every row. |
| Theorem 7.1, first form | [`CheckEqualRows`](CheckEqualRows.lean) | `capacity` | Let a graph have vertex weights *q* ≥ 0 with sum *n*, and let every vertex together with its neighbours have weight at most 1. Then for all *w* ≥ 0 the sum of ∏<sub>*x*∈*S*</sub> *w*(*x*) over the independent sets *S* of *n* vertices is at least ∏<sub>*x*</sub> (*w*(*x*)/*q*(*x*))<sup>*q*(*x*)</sup>. |
| Theorem 7.1, second form | | `entropy` | For the same *q*, some random independent set of *n* vertices contains every *x* with probability *q*(*x*) and has entropy at least ∑ *q*(*x*) log(1/*q*(*x*)). |
| the entropy form for equal rows | | `equal_rows_entropy` | The entropy form of the conjecture for *n* equal rows: copies of one weighted graph, where labels are in conflict if they are copies of the same or of adjacent vertices, and every vertex together with its neighbours has weight at most 1/*n*. |
| the bound for equal rows | | `equal_rows`, `equal_rows_weighted` | The bounds *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> and *n*!/*n*<sup>*n*</sup> under the same assumption, counted and weighted. |
| Theorem 7.2 | | `two_rows` | For two rows with positive weights, under the union condition: a random independent transversal with the prescribed probabilities, density ρ with E ρ² ≤ 2, and relative entropy at most log 2. |
| the constant in it | | `two_rows_sharp` | The constant log 2 is best possible: with two labels of weight 1/2 in each row and conflicts between equal labels, the relative entropy is always log 2. |

The theorems on equality for four rows do not mention the four classes of Theorem 1.2. They follow in one step, which is written in Section 3.2 of the paper and not in Lean.

Two more theorems in `CheckShortRows` are not in this paper. They use the same search and the same random marks, but bound the number of conflicts of each label by *d* in place of the union condition.

| Lean name | Statement |
|---|---|
| `short_rows` | Rows of at most 2*d* labels, and at least 2*d*(*n* − 1) + *k* labels in all: at least *k* *d*<sup>*n*−1</sup>/14000<sup>*n*</sup> independent transversals. |
| `through_every_label` | Rows of 2*d* labels: at least (*d*/14000)<sup>*n*−1</sup> independent transversals through every label. |

## Not proved here

- Theorem 1.2 for five rows. The paper proves it with exact computations. Three rows are in `lean-three-rows`.
- Lemma 3.1, and the identities (3.2) and (3.3) for all graphs. The proof for four rows assumes the union condition from the start.
- Theorem 7.3, on graphs with claw-free components. It has only a written proof.

The lemmas of Sections 4 and 5 (4.1, 4.2 and 5.1) are not stated in `Check….lean`. The counterparts of the first two are `exists_stuck` in `ShortRows/Search.lean` and `Joint.coverage` in `ShortRows/Union.lean`. In place of Lemma 5.1, `sum_prob_certified_le` in `ShortRows/Certificate.lean` has a slightly larger bound, with up to (4e²)<sup>*n*</sup> instead of (4e)<sup>*n*</sup>. The constants in Theorems 5.2 to 5.4 are still those of the paper.

## How it works

`Conflicts` defines the conflicts of a graph on the labels: its edges between different rows. `ShortRows` and `Prescribed` use it.

`FourRows` checks the certificate [`four_rows_short_certificate.json`](../computations/union/four_rows_short_certificate.json), which `scripts/generate.py` writes as Lean data. This is the certificate behind inequality (3.3) of the paper; the script takes a small multiple of one more square out of its first quadratic form. That square vanishes only if every label has conflicts of weight 1/4 in each other row, and `Equality` derives the case of equality from it. `Classes` contains the converse. Lean's kernel multiplies out all terms and compares the coefficients in integers. Neither the data nor the script is trusted, and `native_decide` is not used.

`Pieces` proves Theorem 2.1 as in the paper, with Gurvits's inequality for stable polynomials, from `Gurvits`. Only the capacity step is different: it uses the bound of `EqualRows` (Theorem 7.1) for the graph without edges, where the paper uses the concavity theorem of Marcus and Lopes. Two files in `Gurvits` are shortened copies from [cslib-frontier](https://github.com/cslib-community/cslib-frontier); see [`NOTICE`](NOTICE).

`ShortRows` follows Sections 4 and 5. In place of an algorithm, `Search` takes a state that is extremal: fewest roots, then lexicographically smallest numbers of conflicts. `Marks`, `Certificate` and `Palettes` are the random marks and the union bound, `Descent` the stages and the count, `Constants` and `UnionConstants` the estimates. `Union` proves the theorems of Section 5; `Start` and `Count` are for `short_rows`.

`Prescribed` follows Section 6. The search lemma at the start of that section is `exists_dominating` in `Search`; it has a direct proof here, while the paper derives it from Lemma 4.1. Theorems 6.1 and 6.3 use it. For Theorem 6.2 (b) the paper quotes the topological Hall theorem and Meshulam's theorem. `TopologicalHall` proves the forms of them that are needed, in terms of chains modulo 2: `exists_transversal_of_fills` and `Fills.of_edge`.

`EqualRows` follows the proofs of Theorems 7.1 and 7.2 in the paper.

## Checking it

    lake exe cache get
    lake build

The build ends with the axiom reports. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`. It also prints many warnings that files of `FourRows` import Mathlib without the module system. They have no effect on the proofs.

The proofs are checked by Lean's own kernel. Independent checkers have not been run on them. They were written by AI agents, and no person has reviewed them.

## Licence

The whole project, with this README, is under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
