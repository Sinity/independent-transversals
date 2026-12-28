# Tests for the product bound on a cycle

`python3 -I cycle_check.py 1 60000` (7 seconds, Python 3 only) tests Section 7 of [*Independent choices with load one half*](../../paper/half-load.pdf) on 60,000 random systems. The first argument is the seed. The probabilities of no conflict are computed with transfer matrices, in floating point. This is evidence and not part of the proof.

The other programs of the paper are in [`local-lemma`](../local-lemma/).

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
