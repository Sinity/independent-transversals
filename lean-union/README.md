# Independent transversals under a union condition, in Lean

Lean 4 proofs for the paper *Independent transversals under a union condition* ([PDF](../paper/union-transversals.pdf)). This is a Lake project of its own, separate from the project in the main folder. The case *n* = 3 is in [`lean-three-rows`](../lean-three-rows/), which this project uses for the form with classes. It uses Lean and Mathlib 4.37.1.

There are *n* rows of labels and conflicts between labels of different rows. An independent transversal is a choice of one label from every row without a conflict. The *union condition* says that for every two labels *x*, *y* in conflict, the labels in conflict with *x* or with *y* have total weight at most 1 (or that there are at most *r* of them, if every row has *r* labels).

## Statements

The files `Check….lean` contain the statements, written with Mathlib definitions only, and print the axioms they use. Theorems 1.2, 5.2 to 5.5 and 8.2 assume the union condition; in 1.2 and in Section 5 every row has *r* labels. In the bounds, *L* = log(1/*c*). A *partial transversal* is a set of labels without conflicts that has at most one label in every row.

Theorems 6.2 and 6.3 are about rows of different sizes. Their condition (6.1) says that for every two labels *x*, *y* in conflict, at most min(*s*, *t*) labels are in conflict with *x* or with *y*, where *s* and *t* are the sizes of the rows of *x* and *y*.

| In the paper | File | Lean name | Statement |
|---|---|---|---|
| Section 1, *n* classes | [`CheckExamples`](CheckExamples.lean) | `classes_count` | If the labels fall into *n* classes with *s* labels in every row, and conflicts are between equal classes, then the union condition holds for *r* = *ns*, and there are exactly *n*! *s*<sup>*n*</sup> independent transversals, for every *n*. |
| Section 2, examples | | `hexagon`, `hexagon_Q` | A cycle of six labels in two rows of three: a label with its conflicts has only three labels, but only 3 of the 9 choices are without conflict. |
| | | `octagon` | A cycle of eight labels in two rows of four: the union condition holds, exactly half of the choices are without conflict, and the conflicts do not come from classes. |
| | | `two_classes_not_stable` | The polynomial *Q* = (3*x*² + 4*xy* + 3*y*²)/8 of two classes is not stable. |
| | | `four_bits` | Four bits with odd sum: any three are independent and the union condition holds, but every choice has a conflict. |
| Section 2, two rows | [`CheckTwoRows`](CheckTwoRows.lean) | `two_rows_count`, `two_weighted_rows` | At least *r*²/2 independent transversals; probability at least 1/2. |
| the case of equality | | `two_rows_count_equality`, `two_weighted_rows_equality` | Equality holds if and only if every label is in conflict with exactly *r*/2 labels of the other row, or with weight 1/2 for every label of positive weight. |
| Theorem 1.2, *n* = 4, the bound | [`CheckFourRows`](CheckFourRows.lean) | `four_rows` | At least 3*r*⁴/32 independent transversals. |
| the same, weighted | | `four_weighted_rows` | Independent choices have no conflict with probability at least 3/32. Labels of weight 0 are allowed. |
| Theorem 1.2, *n* = 4, equality | | `four_rows_equality` | Let *r* ≥ 1. There are exactly 3*r*⁴/32 independent transversals if and only if every label is in conflict with exactly *r*/4 labels of each other row, and conflict is transitive between different rows. |
| the same, weighted | | `four_weighted_rows_equality` | The probability is exactly 3/32 if and only if every label of positive weight has conflicts of weight 1/4 in each other row, and conflict is transitive between labels of positive weight in different rows. |
| Theorem 1.2, *n* = 5 | [`CheckFiveRows`](CheckFiveRows.lean) | `five_rows`, `five_weighted_rows` | At least 24*r*⁵/625 independent transversals; probability at least 24/625. |
| the case of equality | | `five_rows_equality`, `five_weighted_rows_equality` | As for four rows, with 24*r*⁵/625 and *r*/5, or 24/625 and 1/5. |
| Theorem 1.2, equality with classes | [`CheckRowClasses`](CheckRowClasses.lean) | `three_rows_classes`, `four_rows_classes`, `five_rows_classes` | There are exactly 2*r*³/9, 3*r*⁴/32 or 24*r*⁵/625 independent transversals if and only if the labels fall into *n* classes, each with *r*/*n* labels in every row, and two labels of different rows are in conflict exactly if they are in the same class. |
| the same, weighted | | `three_weighted_rows_classes`, `four_weighted_rows_classes`, `five_weighted_rows_classes` | Every class has weight 1/*n* in every row. Labels of weight 0 are in some class, but nothing is said about their conflicts. |
| Lemma 3.1 | | `RowClasses.weighted_iff`, `RowClasses.count_iff` | For *n* ≥ 3 rows: the two properties hold if and only if there are such classes. |
| Theorem 3.2 | [`CheckOneInequality`](CheckOneInequality.lean) | `OneInequalityCheck.four_rows`, `OneInequalityCheck.five_rows` | Inequality (3.2) for *n* = 4 and *n* = 5, with the constants of the paper, for all weights and all conflicts. The union condition is not assumed. |
| Lemma 3.3 | [`CheckUnionWeight`](CheckUnionWeight.lean) | `union_weight` | Let *n* ≥ 1, and let a certificate of the form (3.3) hold for all weights and all conflicts on *n* rows. Then the coefficients of its union terms, each times the density of its pattern in *n* disjoint cliques, have the sum *n*(*h*<sub>*n*</sub> − 1) *n*!/*n*<sup>*n*</sup>. The coefficients may have any sign. |
| Proposition 3.4 | [`CheckOneTerm`](CheckOneTerm.lean) | `one_term_fails` | Let *n* ≥ 10. For some weights and conflicts on *n* rows, inequality (3.2) is false with ε = 0 and κ = *n*³(*h*<sub>*n*</sub> − 1) *n*!/*n*<sup>*n*</sup>, where *h*<sub>*n*</sub> is the harmonic number. |
| | | `one_term_fails_all` | For *n* ≥ 13 and every κ ≥ 0 there are such weights and conflicts. |
| Theorem 3.5, four rows | [`CheckFreeSets`](CheckFreeSets.lean) | `free_four_le` | Let the union condition hold for weights on *n* ≥ 5 rows. For independent choices the mean number of sets of four rows without a conflict is at least C(*n*, 4)(1 − 1/*n*)(1 − 2/*n*)(1 − 3/*n*). |
| the case of equality | | `free_four_eq_iff` | Equality holds if and only if every label of positive weight has conflicts of weight 1/*n* in each other row, and conflict is transitive between labels of positive weight in different rows. |
| Theorem 3.5, three rows | | `free_three_le`, `free_three_eq_iff` | The same for sets of three rows and *n* ≥ 4, with C(*n*, 3)(1 − 1/*n*)(1 − 2/*n*). |
| Theorem 2.1 | [`CheckPieces`](CheckPieces.lean) | `factorial_div_pow_le_sum_no_conflict` | If conflicts occur only inside pieces of weight at most 1, independent choices have no conflict with probability at least *n*!/*n*<sup>*n*</sup>. |
| the same, counted | | `pow_mul_factorial_div_pow_le_card` | At least *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> independent transversals for pieces of at most *r* labels. |
| the case of *n* pieces | | `factorial_div_pow_le_permanent` | Van der Waerden's bound for permanents. `factorial_div_pow_mul_prod_le_permanent` and `factorial_div_pow_mul_prod_le_sum_injective` are forms with weights. |
| Theorem 5.2 | [`CheckShortRows`](CheckShortRows.lean) | `union_condition` | Let 0 < *c* ≤ 1. If *h* rows contain a label with more than (1 − *c*)*r* conflicts, there are at least (*cr*/(50(7 + 2*L*)))<sup>*n*−*h*</sup> (*cr*/(3000*n*(1 + log *n* + *L*)))<sup>*h*</sup> independent transversals. |
| Theorem 5.3 | | `union_condition_no_cap` | At least 0.98 (*r*/(12*n*(1 + log *n*)))<sup>*n*</sup> independent transversals. |
| Theorem 5.4 | | `union_condition_partial` | Let 0 < ε ≤ 1. With *k* = (12/ε)(1 + log(1/ε)) ≤ *r*, at least 0.98 (*r*/*k*)<sup>(1−ε)*n*</sup> partial transversals that miss at most ε*n* rows. |
| Theorem 5.5 | [`CheckFewHeavy`](CheckFewHeavy.lean) | `few_heavy` | Let 0 < *c* ≤ 1. If at most *hr* labels have more than (1 − *c*)*r* conflicts, there are at least (*cr*/(50(7 + 2*L*)))<sup>*n*</sup> · (10<sup>5</sup>*n*<sup>2</sup>(1 + log *n*))<sup>−(5*h*/(2*c*) + 2)</sup> independent transversals. |
| the same for fixed *c* and *η* ≥ 0 | | `few_heavy_exponential` | There is a *c*′ > 0 such that there are at least (*c*′*r*)<sup>*n*</sup> of them if at most *ηnr*/(1 + log *n*) labels have more than (1 − *c*)*r* conflicts. |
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
| Theorem 7.3 | [`CheckClawFree`](CheckClawFree.lean) | `claw_free` | Let a graph without claws be divided into parts with no edges between them, for example its components, with a probability distribution ν<sub>*j*</sub> on every part. Choose *n* vertices independently: the *i*-th lies in part *j* with probability *a*<sub>*ij*</sub> and then has the distribution ν<sub>*j*</sub>. For every vertex *v* let the expected number of chosen vertices equal or adjacent to *v* be at most 1. Then with probability at least *n*!/*n*<sup>*n*</sup> the vertices are different and no two are adjacent. |
| used in its proof | | `claw_free_log_concave` | For a claw-free graph with weights ν ≥ 0 let *i*<sub>*k*</sub> be the weighted number of independent sets of *k* vertices. Then (*k*+2) *i*<sub>*k*+2</sub> *i*<sub>*k*</sub> ≤ (*k*+1) *i*<sub>*k*+1</sub>². |
| Theorem 8.1 | [`CheckPrivateColours`](CheckPrivateColours.lean) | `private_set`, `private_set_eq_iff`, `private_rows`, `private_rows_eq_iff` | Rows choose colours independently. If *k* colours each have total probability 1, each of them is chosen by exactly one row with probability at least *n*(*n* − 1)⋯(*n* − *k* + 1)(*n* − *k*)<sup>*n*−*k*</sup>/*n*<sup>*n*</sup>. For a doubly stochastic matrix, the mean number of sets of *k* rows whose colours no other row has is at least C(*n*, *k*) times this. Equality holds in the first bound exactly if every row chooses each of the *k* colours with probability 1/*n*, and in the second, for 1 ≤ *k* ≤ *n*, exactly if all entries are 1/*n*. |
| | | `van_der_waerden_eq_iff` | Equality in van der Waerden's bound holds only for the matrix with all entries 1/*n*. |
| Theorem 8.2 | [`CheckClearRows`](CheckClearRows.lean) | `clear_rows_le` | Let *n* ≥ 2 and choose one label from every row independently. The mean number of rows whose label has no conflict with another chosen label is at least *n*(1 − 1/*n*)<sup>*n*−1</sup>. |
| the case of equality | | `clear_rows_eq_iff` | Equality holds if and only if every label of positive weight has conflicts of weight 1/*n* in each other row, and conflict is transitive between labels of positive weight in different rows. For *n* ≥ 3 these are the *n* classes of Lemma 3.1. |

The theorems with names in `_equality` state the case of equality by two properties of the conflicts, those in `_classes` by the classes of Theorem 1.2. Lemma 3.1 connects the two forms.

Two more theorems in `CheckShortRows` are not in this paper. They use the same search and the same random marks, but bound the number of conflicts of each label by *d* in place of the union condition.

| Lean name | Statement |
|---|---|
| `short_rows` | Rows of at most 2*d* labels, and at least 2*d*(*n* − 1) + *k* labels in all: at least *k* *d*<sup>*n*−1</sup>/14000<sup>*n*</sup> independent transversals. |
| `through_every_label` | Rows of 2*d* labels: at least (*d*/14000)<sup>*n*−1</sup> independent transversals through every label. |

## Not proved here

- Three rows are in `lean-three-rows`, except for the form with classes. The cases *n* = 3 and *n* = 4 of Theorem 3.5 for sets of all *n* rows are Theorem 1.2.
- The example with 59,960 rows in Section 2 is checked by the program [`route_example.py`](../computations/union/route_example.py).

The lemmas of Sections 4 and 5 (4.1, 4.2 and 5.1) are not stated in `Check….lean`. The counterparts of the first two are `exists_stuck` in `ShortRows/Search.lean` and `Joint.coverage` in `ShortRows/Union.lean`. In place of Lemma 5.1, `sum_prob_certified_le` in `ShortRows/Certificate.lean` has a slightly larger bound, with up to (4e²)<sup>*n*</sup> instead of (4e)<sup>*n*</sup>. The constants in Theorems 5.2 to 5.4 are still those of the paper.

## How it works

`Conflicts` defines the conflicts of a graph on the labels: its edges between different rows. `ShortRows` and `Prescribed` use it.

`Rows` is for any number of rows. `Checker` defines the check of a certificate for an inequality as in Theorem 3.2, and `Soundness` proves what a successful check means, with the random labels of `Sample`. `Bound` and `Equality` go from there to the bounds and to the two properties of the conflicts; `Classes` contains the converse. The identity of a certificate does not use the union condition, which is needed only to drop the union term. `General` keeps this term and the last one, and so proves the inequality for all graphs.

`FourRows` and `FiveRows` apply this to the certificates [`four_rows_short_certificate.json`](../computations/union/four_rows_short_certificate.json) and [`five_rows_short_certificate.json`](../computations/union/five_rows_short_certificate.json) behind Theorem 3.2, which `scripts/generate.py` writes as Lean data. The script takes a small multiple of one more square out of the first quadratic form. That square vanishes only if every label has conflicts of weight 1/*n* in each other row, and the case of equality follows from it. Lean's kernel multiplies out all terms and compares the coefficients in integers. Neither the data nor the script is trusted, and `native_decide` is not used.

The comparison for five rows has 125,171 products in 28 parts. Every part imports the one before, only so that Lake checks one part at a time: this takes about five minutes and at most 4 GB of memory.

`UnionWeight` proves Lemma 3.3. `Colours` defines the mean of a function of random colours for a real *t* in place of 1/*k*, by drawing one colour after the other. `Certificate` computes the terms of (3.3) for *k* disjoint cliques, and `Main` compares the derivatives at *t* = 1/*n*.

`OneTerm` proves Proposition 3.4 with two examples in which labels are in conflict if they are in the same class. In `Many`, for *n* ≥ 13, no choice is without conflict. In `Few`, for *n* = 10, 11 and 12, `Count` bounds the number of choices without conflict, and Lean's kernel compares the fractions.

`FreeSets` proves Theorem 3.5. `Pattern` treats weighted sums over four labels, which do not depend on the order of the labels. `Identity` and `IdentityThree` have the identities for four and three labels without conflict, which Lean's kernel checks for every possible pattern. `Terms`, `Numeric` and `Bound` go from there to the bound for four rows, `Equality` treats the case of equality, `Three` sets of three rows, and `Choice` goes over to one label from every row.

`RowClasses` proves Lemma 3.1. `TwoRows` averages the union condition over the conflicts.

`Pieces` proves Theorem 2.1 as in the paper, with Gurvits's inequality for stable polynomials, from `Gurvits`. Only the capacity step is different: it uses the bound of `EqualRows` (Theorem 7.1) for the graph without edges, where the paper uses the concavity theorem of Marcus and Lopes. Two files in `Gurvits` are shortened copies from [cslib-frontier](https://github.com/cslib-community/cslib-frontier); see [`NOTICE`](NOTICE).

`ShortRows` follows Sections 4 and 5. In place of an algorithm, `Search` takes a state that is extremal: fewest roots, then lexicographically smallest numbers of conflicts. `Marks`, `Certificate` and `Palettes` are the random marks and the union bound, `Descent` the stages and the count, `Constants` and `UnionConstants` the estimates. `Union` proves the theorems of Section 5; `Start` and `Count` are for `short_rows`.

`FewHeavy` proves Theorem 5.5. `Sample` has the properties of a sparse random set of labels, and `Start` takes a first independent transversal in it, from Theorem 6.1. `Stages` and `Count` are the stages and the count, as for Theorem 5.2.

`Prescribed` follows Section 6. The search lemma at the start of that section is `exists_dominating` in `Search`; it has a direct proof here, while the paper derives it from Lemma 4.1. Theorems 6.1 and 6.3 use it. For Theorem 6.2 (b) the paper quotes the topological Hall theorem and Meshulam's theorem. `TopologicalHall` proves the forms of them that are needed, in terms of chains modulo 2: `exists_transversal_of_fills` and `Fills.of_edge`.

`EqualRows` follows the proofs of Theorems 7.1 and 7.2 in the paper.

`ClawFree` proves Theorem 7.3. `Switch` gets the inequality of `claw_free_log_concave` by exchanging two independent sets on one component of their symmetric difference; real zeros of the independence polynomial are not used. `Eigen` and `Mixed` prove an inequality of Alexandrov–Fenchel type for a multilinear form that `Factor` identifies with the probability in the theorem. `Capacity` bounds the form one vector at a time, as in Gurvits's proof, `Limit` allows zeros, and `Main` puts this together with Theorem 7.1.

`PrivateColours` proves Theorem 8.1 as in the paper, from van der Waerden's bound in `Gurvits`. The case of equality comes from `Gurvits/Equality.lean`, an adaptation of the proof in [FormalBook](https://github.com/mo271/FormalBook), chapter 24, where it was formalized before.

`ClearRows` proves Theorem 8.2, with tangents in place of Jensen's inequality. `Tangent` has the two inequalities for real numbers. `Bound` uses the averages of `FreeSets`, also for the case of equality.

## Checking it

    lake exe cache get
    lake build

The build ends with the axiom reports. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The proofs are checked by Lean's own kernel. The independent checkers NanoDa and con-ron accepted all 51 theorems whose axioms the files `Check….lean` print, as they were for version 6 of the paper, with everything they depend on, and so did Comparator with Lean's own kernel. They have not been run on the thirteen theorems in `CheckFreeSets`, `CheckPrivateColours`, `CheckFewHeavy` and `CheckClearRows`, which came later. For the six theorems in `CheckExamples` Comparator compared the statements with [`ExamplesChallenge.lean`](ExamplesChallenge.lean) (`lake comparator --config comparator-examples.json`) and checked the proofs with Lean's own kernel and with NanoDa. The proofs were written by AI agents, and no person has reviewed them.

## Licence

The whole project, with this README, is under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
