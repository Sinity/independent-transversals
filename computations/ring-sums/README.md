# Tests for the ring bound

`python3 -I new_statements.py` (20 seconds, Python 3 only) tests statements that are new in [*The ring minimizes weighted sums*](../../paper/ring-sums.pdf): Theorem 1.1 for positive empty weights, the sum (25) for costs between 0 and 1, and an inequality in Section 15.2. It uses random systems and floating point. This is evidence and not part of a proof.

The programs on which the proofs depend are in three older folders: [`soft-ring`](../soft-ring/), [`partial-transversals`](../partial-transversals/) and [`partial-counts`](../partial-counts/). Section 18 of the paper says which part of the proof uses which program.

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
