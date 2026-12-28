# The ring bound for weak conflicts, in Lean

Lean 4 proofs for the paper *Independent transversals with soft conflicts: the ring bound for weak conflicts* ([PDF](../paper/soft-conflicts.pdf)). This is a Lake project of its own. It uses Lean and Mathlib 4.37.1 and nothing from the main project.

It also has a theorem for every strength *u* ≤ 1 in which rows may stay empty, from Section 9 of *The ring bound for soft conflicts up to strength 18/25* ([PDF](https://github.com/Sinity/independent-transversals/blob/98311fdd44b7761c3bca377e0a40574a9ba3c67b/paper/soft-ring.pdf)). The main theorem of that paper, for *u* ≤ 18/25 without empty rows, has a written proof and is not in Lean.

One paper now replaces both: [*The ring minimizes weighted sums*](../paper/ring-sums.pdf). There Theorem 1.1 below is Theorem 1.2 C, Theorem 1.2 is Theorem 1.4, and the theorem on empty rows is Theorem 1.2 A. Its Table 1 lists the Lean names. The numbers on this page are those of the earlier papers.

**This does not prove the conjecture on the number of independent transversals.** That is the case *u* = 1 below. Without empty rows the theorem here holds for *u* ≤ 1/220.

There are *n* ≥ 3 rows of 2*d* labels, *d* ≥ 1, and one label is chosen from every row. Let *s* = √(1 − *u*).

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 1.1 | `SoftConflictsCheck.ring_bound` | Two labels are in conflict if they are adjacent in a graph, and every label has at most *d* neighbours in other rows. For 0 ≤ *u* ≤ 1/220 the sum of (1 − *u*)<sup>number of conflicts</sup> over all choices is at least *d*<sup>*n*</sup>((1 + *s*)<sup>*n*</sup> + (1 − *s*)<sup>*n*</sup>). For *u* > 0 equality holds if and only if the graph is a ring. |
| Theorem 1.2 | `SoftConflictsCheck.log_bound` | A stronger inequality for conflicts with values in [0, 1] and 0 ≤ *u* ≤ 1/100, with explicit gains for missing conflicts and for the distance from conflicts between halves of rows. |
| Section 1 | `CheckRemarks.total_eq_expected` | If every edge is kept independently with probability *u*, the expected number of choices without a conflict is the sum in Theorem 1.1. |
| Section 1 | `CheckRemarks.jensen`, `CheckRemarks.simple_bound` | The simple bound for comparison: the sum is at least (2*d*)<sup>*n*</sup>(1 − *u*)<sup>*μ*</sup> for *u* < 1, where *μ* is the mean number of conflicts, and at least (2*d*)<sup>*n*</sup>(1 − *u*)<sup>*n*/4</sup> for 0 ≤ *u* < 1. |
| Section 7 | `CheckRemarks.two_rows` | For two rows with all loads 1/2 the mean is 1 − *u*/2, for all conflicts with these loads. |

**With empty rows, for 0 ≤ *u* ≤ 1 and *n* ≥ 1.** Choose at most one label from every row. These are the statements of Theorem 4 in [its first edition](https://github.com/Sinity/independent-transversals/blob/98311fdd44b7761c3bca377e0a40574a9ba3c67b/paper/soft-ring.pdf), without the case of equality, which has a written proof there.

| Lean name | Statement |
|---|---|
| `EmptyRowsCheck.graph_bound` | Every label has at most *d* neighbours in other rows. If an empty row has the weight *ud*/2 and an adjacent pair of chosen labels the weight 1 − *u*, the sum over all choices is at least *d*<sup>*n*</sup>(2<sup>*n*</sup> + (*u*/2)<sup>*n*</sup>). For *n* ≥ 3 this is the value of the ring. |
| `EmptyRowsCheck.ring_bound` | Labels with masses, 2 in every row, and costs *κ* in [0, 1] with loads at most 1. An empty row has the weight *z* = *l* + *u*/*l* − 2, *l* ≥ 2, and a chosen pair the factor 1 − *uκ*. The sum is at least *l*<sup>*n*</sup> + (*u*/*l*)<sup>*n*</sup>. |
| `EmptyRowsCheck.ring_bound_two` | The case *l* = 2, *z* = *u*/2. |

[`Check.lean`](Check.lean) contains the two theorems, written with Mathlib definitions only, and prints the axioms they use. [`SoftConflictsChallenge.lean`](SoftConflictsChallenge.lean) has the same definitions and the statements with `sorry`, as the input for Comparator. [`CheckRemarks.lean`](CheckRemarks.lean) and [`RemarksChallenge.lean`](RemarksChallenge.lean) do the same for the remarks, and [`CheckEmptyRows.lean`](CheckEmptyRows.lean) and [`EmptyRowsChallenge.lean`](EmptyRowsChallenge.lean) for empty rows. Edges inside a row are allowed in `ring_bound` and play no role.

## Files

In `SoftConflicts`: `Statement` has the statement for graphs with the constant as a parameter, `Numbers` Lemma 6.1, `Mean` Lemma 5.1, `Second` Lemma 3.1, `Third` Lemma 5.2, `Link` Lemma 4.1, `Round` Lemma 4.2, `Pieces` and `Lower` Lemma 6.2, `Main` the end of the proof, `Graph` the case of graphs, and `Remarks` the remarks of Sections 1 and 7. Section 9 of the paper says where the Lean proof differs from the text.

In `EmptyRows`: `Algebra` has the numbers and the polynomial certificate, `Step` the inequality for one step and the cases of one and two rows, `Count` the sum over all choices, `Avoid` the induction on the number of rows, and `Main` the comparison in *l*.

## Checking it

    lake exe cache get
    lake build
    lake comparator --config comparator.json
    lake comparator --config comparator-remarks.json
    lake comparator --config comparator-empty-rows.json

The build ends with the axiom report. All statements use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside the three Challenge files.

The proofs are checked by Lean's own kernel. For the remarks Comparator compared the statements with `RemarksChallenge.lean` and accepted the proofs with Lean's kernel and with the independent checker NanoDa. For the three theorems on empty rows it did the same with `EmptyRowsChallenge.lean`. No independent checker has been run on the two theorems in `Check.lean`. The proofs were written by AI agents, and no person has reviewed them.
