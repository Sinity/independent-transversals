# Tests for the ring bound

`python3 -I new_statements.py` (20 seconds, Python 3 only) tests statements that are new in [*The ring minimizes weighted sums*](../../paper/ring-sums.pdf): Theorem 1.1 for positive empty weights, the sum (25) for costs between 0 and 1, and an inequality in Section 15.2. It uses random systems and floating point. This is evidence and not part of a proof.

Run `python3 -IB activity.py` for the exact bounds in Section 7.2 (Python 3 standard library). It checks the improvement from freeing conflicts in two stages, the two loss estimates in (26), and the continuation in (27) through *r* = 0.63. This reaches activity 6300/1369, including 4.6, and gives the seven stability estimates for *t* ≥ 2 in Theorem 1.3. The last interval uses polynomial signs on closed boxes. The program checks all 530 coefficients after clearing denominators. Its rational checks are part of the written proof. The combinatorial argument and the transfer to real costs are in the paper.

For hard conflicts the [Lean proofs](../../lean-partial-counts/README.md#total-weight-and-row-probabilities) give the total bound independently through activity 6300/1369, including the graph and empty-weight forms. They use a separate [joint estimate](../../lean-partial-counts/Weight/PairPre.lean) on thirty intervals and prove the final derivative estimate in (27). The stability coefficients differ from those in the written proof. The extension to fractional costs in §7.3 remains written.

The other programs used in the proofs are in three older folders: [`soft-ring`](../soft-ring/), [`partial-transversals`](../partial-transversals/) and [`partial-counts`](../partial-counts/). Section 18 of the paper says which part of the proof uses which program.

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
