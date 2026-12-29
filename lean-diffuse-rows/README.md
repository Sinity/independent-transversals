# Rows whose conflicts are spread over other rows, in Lean

The paper named below is now divided between two papers. The theorem proved here is Theorem 8.2 of [*Counting independent transversals at twice the maximum degree*](../paper/independent-transversals.pdf). The numbers below are those of the [earlier paper](../paper/special-classes.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proof of Theorem 3.1 of *When are there at least 2d^n independent transversals?* ([PDF](../paper/special-classes.pdf)). This Lake project uses the library `NestedHalves` of the [main project](../), and Lean and Mathlib 4.37.1.

Part of this theorem is contained in Theorem 1 of Lin and Mudrock, [arXiv:2612.22875](https://arxiv.org/abs/2612.22875): the bound with 1.47 *d* for *n* ≥ 24, if *link(i, j)* = *link(j, i)* for all pairs of rows. Section 3 of the paper compares the two.

A graph has *n* rows of 2*d* vertices; edges inside a row play no role. For two rows *j* and *i* let *link(j, i)* be the largest number of neighbours that a vertex of row *j* has in row *i*. *N* is the number of independent transversals.

| Lean name | Statement |
|---|---|
| `two_mul_pow_le_of_sum_link_le` | Every vertex has at most *d* neighbours in other rows, and for every row *i* the numbers *link(j, i)* add up to at most 1.47 *d*. Then *N* ≥ 2*d*<sup>*n*</sup>. |
| `pow_mul_exp_le_of_sum_link_le` | The same with *c d*, *c* < 2, in place of 1.47 *d*: *N* ≥ *d*<sup>*n*</sup> e<sup>*n g*(*c*)</sup> with *g*(*c*) = (log 2 + log(2 − *c*))/3 + log(3 − *c*)/6. |
| `two_mul_pow_le_of_link_le_half` | If every *link(j, i)* is at most *d*/2, sums up to 1.5 *d* are enough for *N* ≥ 2*d*<sup>*n*</sup>. |
| `pow_mul_exp_le_of_link_le` | The bound behind this, for links of at most *δd*, *δ* ≤ 1, and sums of at most *c d*, *c* < 2. The degrees need no bound of their own. |

[`DiffuseRows/Main.lean`](DiffuseRows/Main.lean) has the statements and the end of the proof. `Greedy` shows that every order of the rows gives a lower bound, a product over the rows. `Orders` pairs every order with its reverse and takes the average. For at most seven rows the theorem on nested halves in the main project is used.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside [`DiffuseRowsChallenge.lean`](DiffuseRowsChallenge.lean), which has the statements without proofs. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine. The proofs were written by AI agents, and no person has reviewed them.
