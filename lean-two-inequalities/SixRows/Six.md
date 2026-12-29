# The second deletion inequality on six weighted rows

This result is part of [*An inequality for deleting one row*](../../paper/deleted-rows.pdf): Theorem 1.3 (a) for six rows.

Sinity · 27 December 2026 · Supplement to [Two inequalities for counting independent transversals](../../paper/two-inequalities.pdf), version 2

Take six rows of labels with the [weights and conflicts of the paper](../Definitions.lean). Each row has total mass two. For each label, the labels in other rows with which it conflicts have total mass at most one. All masses are nonnegative.

Delete row $i$. Let $Z_i$ be the sum of the weights of the conflict-free choices of one label from each of the five remaining rows. A choice has weight equal to the product of its five label masses.

**Theorem.** Every $Z_i$ is positive and

$$
\sum_{i=1}^{6}\frac{1}{Z_i}\le 1.
$$

This proves the second deletion inequality for systems on six rows. It leaves the general case open. There is also a [written proof](https://sinity.github.io/math/preprints/deletions/deletions.pdf).

**Equality.** Leave out labels of mass zero. The sum is 1 exactly for the following systems.

| System | Deletion counts |
|---|---|
| a ring of six rows, or two rings of three | 6, 6, 6, 6, 6, 6 |
| a ring of four, and two rows whose only conflicts are with each other, of mass one for every label | 8, 8, 8, 8, 4, 4 |
| a ring of five, and a row without conflicts | 10, 10, 10, 10, 10, 2 |

In a ring each row has two halves of mass one, and all labels of the second half are in conflict with all of the first half of the next row.

The *link mass* of two rows is the sum of the products of the masses over all conflicts between them. In Lean the systems are described by link masses. Every label has its partners in one row. Either the link masses at each row add up to 2 and some link mass is 1, or one row has no conflicts, the link masses at the other rows add up to 2, and no link mass is above 1. Lean also proves the three lists of counts, that every link mass is then 0, 1 or 2, and that the parts of two rows with link mass 1 that face each other are completely in conflict. The table follows: the rows linked with mass 1 form cycles of length at least three. That last step is not part of the Lean files.

## Why the constant is sharp

Arrange six rows on a circle. Give each row two unit labels, 0 and 1. Put a conflict between label 1 in each row and label 0 in the next row. After any deletion, read the remaining five rows in order, starting just after the missing row. A valid string consists of a run of zeros followed by a run of ones. It can start with any number of zeros from zero to five. Thus all six deletion counts equal six.

With no conflicts each count is $2^5=32$, so the sum drops to $3/16$.

## The companion inequality

[Zijun Meng, Corollary 2](https://hexagonmath.org/pdf/2612.08945v1) proves the **first** deletion inequality for up to six rows. For six rows, write $Z$ for the weight of the choices on all six. Combining that result with the one above gives

$$
2 \le \sum_i Z/Z_i = Z\sum_i 1/Z_i \le Z.
$$

If $Z=2$, equality holds in the first inequality, so Meng's classification identifies the ring after zero-mass labels are removed. This observation uses that paper. The Lean files below prove the second inequality independently.

## Reading the proof

Start at [Statement.lean](Statement.lean). It gives the inequality (`six_rows_reciprocal`), the case of equality (`six_rows_equality`), the counts (`six_rows_counts`) and the links (`six_rows_links`) in terms of the definitions of the paper, with only the system conditions and the number of rows as hypotheses. [SixRows.lean](SixRows.lean) proves `ChargeJoin.six` for the paper's `SecondInequality`.

1. [Dual](Dual.lean), [Corners](Corners.lean), [Bound](Bound.lean) and [Finish](Finish.lean) reduce the six-number comparison to estimates that can be checked on the deletion counts.
2. [Bridge](Bridge.lean) uses the [four-row inequality](../FiveRows/Four.lean) from the five-row proof. [Induced](Induced.lean) combines the contributions of pairs, wedges, stars and paths. These estimates retain information about conflicts that share a label.
3. [ChargeJoin](ChargeJoin.lean) isolates a remaining inequality for selections of four or five rows. [Price](Price.lean) bounds the contributions of pairs of rows. [Redistribute](Redistribute.lean) adds those bounds and proves the remaining inequality for every selection. This discharges the auxiliary hypothesis of `six_of_funding`.
4. [Tight](Tight.lean) shows that equality for the six numbers makes one of the bounds for sums of deletion counts an equality. This leaves two cases: no row has a deficit, or one row is free and the others have no deficit.
5. [PairReduction](PairReduction.lean) treats two rows with link mass 2. Remove one of them. The other one is then free, and the sum of the reciprocals does not change. So the [five-row theorem](../FiveRows/Equality.lean) applies.
6. [Rigid](Rigid.lean) treats the other systems. All link masses are 0 or 1, and a label with partners in two rows would make some count too large. [SixEquality](SixEquality.lean) computes the counts of the remaining systems and proves the converse.

## Reproduction

From the parent Lake project, with Lean and Mathlib 4.37.1, run

```sh
lake exe cache get
lake build Check FreeLabel.Restrict FreeLabel.Split TwoInequalities.EqualitySystems
lake env bash SixRows/check.sh
```

The script builds the supplement in a fresh temporary directory. It shares files with [FiveRows](../FiveRows/Five.md). The last step checks that the four expanded statements use only `propext`, `Classical.choice` and `Quot.sound`. This supplement is separate from the original paper's external checks.

AI systems developed and checked the argument, formalization and exposition under Sinity's direction. No independent human review is claimed.
