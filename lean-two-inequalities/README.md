# Two inequalities for counting independent transversals, in Lean

Lean 4 proofs for the paper *Two inequalities for counting independent transversals* ([PDF](../paper/two-inequalities.pdf)). This is a Lake project of its own. It uses Lean and Mathlib 4.37.1 and nothing from the main project.

Let the vertices of a graph of maximum degree at most *d* be divided into *n* rows of 2*d*. It is conjectured that there are always at least 2*d*<sup>*n*</sup> independent transversals. The paper proposes two inequalities that together give this bound. They concern the count *Z* for all rows and the counts *Z<sub>r</sub>* for all rows but one:

- the sum of *Z*/*Z<sub>r</sub>* over the rows is at least 2;
- the sum of 1/*Z<sub>r</sub>* over the rows is at most 1.

Here *Z* and *Z<sub>r</sub>* are counts with weights: every row has labels of total mass 2, and the labels in conflict with one label have total mass at most 1. For graphs every vertex gets the mass 1/*d*.

**This does not prove the conjecture.** Both inequalities are open in general. The second one alone, for all systems, would give more than *d*<sup>*n*</sup>. The paper proves each of them for several classes.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 1.1 (a) | `two_le_of_both` | If a system satisfies both inequalities, *Z* ≥ 2. |
| Theorem 1.1 (b) | `le_count_of_free_row`, `le_count_of_second` | If the second inequality still holds after a row without conflicts is added, *Z* ≥ 2/(2 − *h*) > 1, where *h* is the sum of 1/*Z<sub>r</sub>*. The first name is for one system, the second for the case that all systems satisfy the second inequality. |
| Corollary 1.2 | `pow_lt_transversalCount`, `two_mul_pow_le_transversalCount` | If all systems satisfy the second inequality, there are more than *d*<sup>*n*</sup> independent transversals; if all satisfy both, at least 2*d*<sup>*n*</sup>. |
| Theorem 3.1 | `two_partner_rows` | The second inequality holds if every row has conflicts with at most two other rows. |
| Theorem 4.1 | `one_partner_row` | The second inequality holds if all partners of each label lie in one row, which may depend on the label. Then also *Z* ≥ 2, and the sum of all *Z<sub>r</sub>* is at least *n*². |
| Theorem 6.10, second inequality | `small_links`, `small_links_of_sqrt` | The second inequality, and *Z* ≥ 2, under a condition on the link masses *e<sub>bc</sub>*, the masses of the conflicts between two rows. For the second name the condition is that the sum of max(*e<sub>bc</sub>*, √*e<sub>bc</sub>*) over *c* is at most 2 for every row *b*. |

The next statements are about systems with one more label in every row, the free label, of mass *z<sub>r</sub>* > 0 and without conflicts. Write *g<sub>r</sub>* = *Z*/*Z<sub>r</sub>* and *s<sub>r</sub>*² = *z<sub>r</sub>*² + 4*z<sub>r</sub>*.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 6.1 | `star`, `count_eq` | An inequality for all systems, between the first two moments of the free mass in the rows. |
| Theorem 6.3 | `parts_sum`, `parts_row`, `parts_prod` | For systems in which the other rows block at most mass 1 of a row through each of their parts, the sum of *g<sub>r</sub>* − *s<sub>r</sub>*²/*g<sub>r</sub>* is at least 0, some row has *g<sub>r</sub>* ≥ *s<sub>r</sub>*, and *Z* has the lower bound of the paper. |
| after Theorem 6.3 | `forest_sum`, `forest_row`, `forest_prod`; `smallParts_of_forest`, `smallParts_of_mass` | Two classes with this property: the rows with conflicts form a forest; or the labels of a row with partners in any one part have mass at most 1. |
| (6.4) to (6.2) | `sum_blocked_le_of_pathIneq`, `goodRow_of_pathIneq` | What follows from this inequality for the same system. |
| Proposition 6.6 | `ring_bound`, `path_bound`, `sharp_bound`; `two_le_of_ringIneq`, `one_le_of_goodRow`, `two_le_of_sharpIneq` | If one of three inequalities holds for a system and whenever some of its rows are left out, there are lower bounds for *Z*, with free labels and without. |
| the same for graphs | `transversals_of_goodRow`, `transversals_of_pathIneq`, `transversals_of_ringIneq`, `transversals_of_sharpIneq` | If all systems satisfy the inequality, there are at least *d*<sup>*n*</sup> (the first two) or 2*d*<sup>*n*</sup> (the last two) independent transversals. |

**Not in Lean:** Theorems 2.1, 2.2, 4.4, 5.1, 5.3, 6.4 and 6.7, the part of Theorem 6.10 with free labels, the remark after Proposition 6.6, and Section 7. The theorems among them have written proofs. The case of three rows in Section 7 uses a computation, see [`computations/two-inequalities`](../computations/two-inequalities/).

[`Check.lean`](Check.lean) and [`CheckFree.lean`](CheckFree.lean) have the statements, written with Mathlib definitions only, and print the axioms they use.

## Files

- [`Definitions.lean`](Definitions.lean), [`FreeDefinitions.lean`](FreeDefinitions.lean): systems, counts, the two inequalities, and what is needed for free labels.
- `TwoInequalities`: `MatchingSum` has the signed sum over matchings of Lemma 4.2, `Ring` Lemma 3.4, `Thin` and `Cycle` the case that every row is linked to at most two others, `Transfer` Lemma 4.3, `Systems` the link masses and Lemma 6.8, `OnePartner` Lemma 4.2, `Second` the second inequality for Theorems 3.1, 4.1 and 6.10, `Counts` Theorem 1.1 and Corollary 1.2.
- `FreeLabel`: `Choices` has the counts with free labels, `Star` Theorem 6.1, `Split` independent parts of the rows, `Variance` Lemma 6.2, `Forest` Theorem 6.3 and forests, `RingValue` the numbers *R<sub>n</sub>*(*z*) and *λ*(*z*), `Minimum`, `Criterion` and `Restrict` Proposition 6.6.
- [`TwoInequalitiesChallenge.lean`](TwoInequalitiesChallenge.lean): all statements that Comparator compares, without proofs. `TwoInequalitiesSolution.lean` imports the proofs.

The Lean proof of Theorem 3.1 differs from the paper: it compares *Z* with the signed sum over matchings (Lemma 6.8) instead of using Lemma 3.3 and a known theorem.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom reports from Check.lean and CheckFree.lean
export PATH="$(lean --print-prefix)/bin:$PATH"   # Comparator needs nanoda_bin from the Lean toolchain
lake comparator --config comparator.json
```

All 31 theorems in `comparator.json` use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` outside `TwoInequalitiesChallenge.lean`. Comparator accepted them on our own machine, with Lean's own kernel and with the independent checker NanoDa. This shows that the proofs prove the statements in `TwoInequalitiesChallenge.lean`. It does not show that these statements say what the paper says: that was checked by reading them, by AI agents. To check it yourself, read that file with `Definitions.lean` and `FreeDefinitions.lean`; together they are short.

The proofs were written by AI agents, and no person has reviewed them.
