# Checks for the weighted counting conjecture

These programs belong to [*A weighted counting conjecture for independent transversals*](../../paper/weighted-counts.pdf). They need Python 3.10 or later, and `check_weights.py` also NumPy. Run them in this folder.

| Command | What it does | Used in a proof |
| --- | --- | --- |
| `python3 endpoints.py` | The numbers of Table 2 and those used for (9.1), in rational arithmetic | yes |
| `python3 star_cut.py` | The numbers of Table 3 and Corollary 10.2, in rational arithmetic | yes |
| `python3 forbidden_pairs.py` | Tests the construction of Theorem 3.1 on random relations and computes the least information in examples for Theorem 3.2, in floating point | no |
| `python3 check_weights.py` | Tests (2.1), Proposition 5.1 and Lemma 6.2 on small random graphs, in floating point | no |

Together they take less than a minute. `star_cut.py` and `forbidden_pairs.py` are the programs of [`star-cut`](../star-cut/) and [`forbidden-pairs`](../forbidden-pairs/) with the theorem numbers of the new paper.

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
