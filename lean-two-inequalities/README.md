# Two inequalities for counting independent transversals, in Lean

The paper with this title is now part of [*An inequality for deleting one row*](../paper/deleted-rows.pdf). The numbers below are those of the [earlier paper](../paper/two-inequalities.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proofs for the paper *Two inequalities for counting independent transversals* ([PDF](../paper/two-inequalities.pdf)). This is a Lake project of its own. It uses Lean and Mathlib 4.37.1 and imports nothing from the main project; one proof, in `FreeLabel/Haxell.lean`, is copied from there.

Let the vertices of a graph of maximum degree at most *d* be divided into *n* rows of 2*d*. It is conjectured that there are always at least 2*d*<sup>*n*</sup> independent transversals. The paper proposes two inequalities that together give this bound. They concern the count *Z* for all rows and the counts *Z<sub>r</sub>* for all rows but one:

- the sum of *Z*/*Z<sub>r</sub>* over the rows is at least 2;
- the sum of 1/*Z<sub>r</sub>* over the rows is at most 1.

Here *Z* and *Z<sub>r</sub>* are counts with weights: every row has labels of total mass 2, and the labels in conflict with one label have total mass at most 1. For graphs every vertex gets the mass 1/*d*.

**Supplement · 27 December 2026.** [Partial choices at positive activity](Activity/Activity.md): the exact activity up to which every row of every system is used at least as often as in a long ring, with the resulting bound for the total weight. Lean proofs of both directions. In the same range also the comparison with the ring of the same size, for every row and for the total weight.

**Supplement · 28 December 2026.** [The second deletion inequality on seven weighted rows](SevenRows/Seven.md) extends the bound to seven rows. The equality case is not in Lean. The project writes its data from certificates and is built separately, in several hours of processor time.

**Supplement · 27 December 2026.** [The second deletion inequality on six weighted rows](SixRows/Six.md) extends the bound to six rows and characterizes equality in Lean.

**Supplement · 27 December 2026.** [The second deletion inequality on five weighted rows](FiveRows/Five.md) extends the bound to five rows and characterizes equality in Lean.

**Supplement · 27 December 2026.** [The second deletion inequality on forests](Forests.md) holds for any number of rows and arbitrary link masses under the paper’s hypotheses. The note includes a Lean proof.

**Supplement · 28 December 2026.** [`Chains.lean`](Chains.lean) has the final summation in the proof of Theorem 1.4 of [*Deleting a row of a cactus or of a long subdivision*](../paper/cacti-and-subdivisions.pdf). The bounds on the single counts are hypotheses there; they have a written proof. Check it with `lake build Definitions` and `lake env lean Chains.lean`.

**This does not prove the conjecture.** Both inequalities are open in general. The second one alone, for all systems, would give more than *d*<sup>*n*</sup>. The paper proves each of them for several classes.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 1.1 (a) | `two_le_of_both` | If a system satisfies both inequalities, *Z* ≥ 2. |
| Theorem 1.1 (b) | `le_count_of_free_row`, `le_count_of_second` | If the second inequality still holds after a row without conflicts is added, *Z* ≥ 2/(2 − *h*) > 1, where *h* is the sum of 1/*Z<sub>r</sub>*. The first name is for one system, the second for the case that all systems satisfy the second inequality. |
| Corollary 1.2 | `pow_lt_transversalCount`, `two_mul_pow_le_transversalCount` | If all systems satisfy the second inequality, there are more than *d*<sup>*n*</sup> independent transversals; if all satisfy both, at least 2*d*<sup>*n*</sup>. |
| Theorem 2.1 | `at_most_four_rows` | The second inequality holds for at most four rows. |
| Theorem 2.1, equality | `equality_one_or_two_rows`, `equality_three_rows`, `equality_four_rows`, `links_for_equality`, `equality_four_rows_systems` | When the sum of 1/*Z<sub>r</sub>* is exactly 1. |
| Theorem 2.2 | `first_of_forest`, `first_of_three_rows`, `first_of_two_labels` | The first inequality holds if the rows with conflicts form a forest, for at most three rows, and for two labels of mass 1 in every row. |
| Theorem 3.1 | `two_partner_rows` | The second inequality holds if every row has conflicts with at most two other rows. |
| Theorem 4.1 | `one_partner_row` | The second inequality holds if all partners of each label lie in one row, which may depend on the label. Then also *Z* ≥ 2, and the sum of all *Z<sub>r</sub>* is at least *n*². |
| Theorem 4.4 | `first_of_one_partner_row` | The first inequality holds if all partners of each label lie in one row and every row has conflicts with at most two others. |
| Theorem 5.1, Lemma 5.2 | `small_parts`, `count_avoiding` | The second inequality holds if the rows with conflicts form a forest and the labels of a row with partners in any one other row have mass at most 1. |
| Theorem 5.3 | `forest_of_five_rows` | The second inequality holds for a forest of at most five rows. |
| Theorem 6.10, second inequality | `small_links`, `exists_of_sqrt`, `small_links_of_sqrt` | The second inequality, and *Z* ≥ 2, under a condition on the link masses *e<sub>bc</sub>*, the masses of the conflicts between two rows. The other two names are for a simpler condition: the sum of max(*e<sub>bc</sub>*, √*e<sub>bc</sub>*) over *c* is at most 2 for every row *b*. |

The next statements are about systems with one more label in every row, the free label, of mass *z<sub>r</sub>* > 0 and without conflicts. Write *g<sub>r</sub>* = *Z*/*Z<sub>r</sub>* and *s<sub>r</sub>*² = *z<sub>r</sub>*² + 4*z<sub>r</sub>*.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 6.1 | `star`, `count_eq` | An inequality for all systems, between the first two moments of the free mass in the rows. |
| Theorem 6.3 | `parts_sum`, `parts_row`, `parts_prod` | For systems in which the other rows block at most mass 1 of a row through each of their parts, the sum of *g<sub>r</sub>* − *s<sub>r</sub>*²/*g<sub>r</sub>* is at least 0, some row has *g<sub>r</sub>* ≥ *s<sub>r</sub>*, and *Z* has the lower bound of the paper. |
| after Theorem 6.3 | `forest_sum`, `forest_row`, `forest_prod`; `smallParts_of_forest`, `smallParts_of_mass` | Two classes with this property: the rows with conflicts form a forest; or the labels of a row with partners in any one part have mass at most 1. |
| Theorem 6.4 and the remark after it | `blocks_sum`, `blocks_row`, `blocks_prod`; `oneRowOrBlock_of_partners` | The same three statements if every label has all its partners in one row or lies in a block. This holds if two partners of a label in different rows are always in conflict. |
| Theorem 6.7 | `two_links_sum`, `two_links_row`, `two_links_prod` | The same if every row has conflicts with at most two others. |
| Theorem 6.10, free labels | `small_links_sum`, `small_links_row`, `small_links_prod` | The same under the condition on the link masses. |
| (6.4) to (6.2) | `sum_blocked_le_of_pathIneq`, `goodRow_of_pathIneq` | What follows from this inequality for the same system. |
| Proposition 6.6 | `ring_bound`, `path_bound`, `sharp_bound`; `two_le_of_ringIneq`, `one_le_of_goodRow`, `two_le_of_sharpIneq` | If one of three inequalities holds for a system and whenever some of its rows are left out, there are lower bounds for *Z*, with free labels and without. |
| Remark after Proposition 6.6 | `path_bound_of_critical`, `one_le_of_critical`, `transversals_of_critical` | For the bound *d*<sup>*n*</sup> it is enough to look at the points where all rows have *g<sub>r</sub>* = *s<sub>r</sub>*. |
| Haxell's theorem with masses | `plainCount_pos` | The count without free labels is positive for every system. The remark after Proposition 6.6 uses it. |
| Proposition 6.6 for graphs | `transversals_of_goodRow`, `transversals_of_pathIneq`, `transversals_of_ringIneq`, `transversals_of_sharpIneq` | If all systems satisfy the inequality, there are at least *d*<sup>*n*</sup> (the first two) or 2*d*<sup>*n*</sup> (the last two) independent transversals. |

**Not in Lean:** the path identity (Lemma 6.5; Lean has only the sign that Theorem 6.4 needs), the remark after Theorem 6.7 on conflicts with strengths between 0 and 1, the remark on average numbers of partner rows after Theorem 6.10, and Section 7. The case of three rows in Section 7 uses a computation, see [`computations/two-inequalities`](../computations/two-inequalities/).

The files `Check….lean` have the statements, written with Mathlib definitions only, and print the axioms they use: [`Check.lean`](Check.lean) Sections 1 to 5 and the second inequality of Theorem 6.10, [`CheckEquality.lean`](CheckEquality.lean) the systems with equality for four rows, [`CheckFree.lean`](CheckFree.lean) Theorems 6.1 and 6.3 and Proposition 6.6, [`CheckBlocks.lean`](CheckBlocks.lean) Theorem 6.4, [`CheckTwoLinks.lean`](CheckTwoLinks.lean) Theorem 6.7, [`CheckSmallLinks.lean`](CheckSmallLinks.lean) Theorem 6.10 with free labels, and [`CheckCritical.lean`](CheckCritical.lean) the remark after Proposition 6.6.

## Files

- [`Definitions.lean`](Definitions.lean): systems, counts, the two inequalities, what is needed for free labels, and rings.
- `TwoInequalities`: `MatchingSum` has the signed sum over matchings of Lemma 4.2, `Ring` Lemma 3.4, `Thin` and `Cycle` the case that every row is linked to at most two others, `Transfer` Lemma 4.3, `Systems` the link masses and Lemma 6.8, `OnePartner` Lemma 4.2, `Second` the second inequality for Theorems 3.1, 4.1 and 6.10, `First` Theorem 4.4, `Forests` Section 5, `SmallSets` Theorems 2.1 and 2.2 for few rows, `Equality` and `EqualitySystems` the cases of equality, `Counts` Theorem 1.1 and Corollary 1.2.
- `FreeLabel`: `Choices` has the counts with free labels, `Star` Theorem 6.1, `Split` independent parts of the rows, `Variance` Lemma 6.2, `Forest` Theorem 6.3 and forests, `RingValue` the numbers *R<sub>n</sub>*(*z*) and *λ*(*z*), `Minimum`, `Criterion` and `Restrict` Proposition 6.6, `Critical` the remark after it, `Haxell` Haxell's theorem with masses (with `Trans`, `Trans.insert` and `dominated` from `DegreeTwo/Entropy/Positive.lean` of the main project), `Signs`, `Blocks` and `BlockVariance` Theorem 6.4, `TwoLinks` Theorem 6.7, `SmallLinks` Theorem 6.10.
- [`TwoInequalitiesChallenge.lean`](TwoInequalitiesChallenge.lean): all statements that Comparator compares, without proofs. `TwoInequalitiesSolution.lean` imports the proofs.

The Lean proof of Theorem 3.1 differs from the paper: it compares *Z* with the signed sum over matchings (Lemma 6.8) instead of using Lemma 3.3 and a known theorem.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom reports from the files Check….lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json
```

All 59 theorems in `comparator.json` use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` outside `TwoInequalitiesChallenge.lean`. Comparator accepted them on our own machine, with Lean's own kernel and with the independent checker NanoDa. This shows that the proofs prove the statements in `TwoInequalitiesChallenge.lean`. It does not show that these statements say what the paper says: that was checked by reading them, by AI agents. To check it yourself, read that file with the three files of definitions; together they are short.

The proofs were written by AI agents, and no person has reviewed them.
