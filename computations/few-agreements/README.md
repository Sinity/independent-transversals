# Exact checks for few agreements

These programs belong to [*Independent transversals with few agreements*](../../paper/few-agreements.pdf). They need Python 3 only. Run them in this folder.

| Command | What it checks | Time |
| --- | --- | --- |
| `python3 -I constants.py` | All numbers in the proofs of Theorems 1 and 4, and Table 1, with rational bounds for the logarithms | 7 s |
| `python3 -I five_rows.py` | The example with five rows and *d* = 12 in Section 9, in exact fractions | 1 s |
| `python3 -I limits.py` | The graphs with 325 and 645 rows in Section 12, in exact fractions | 1 s |
| `python3 -I small_cases.py` | Two identities at the end of the proof of Lemma 11, by exact evaluation. Also tests of the rule (5) and of Lemma 11 on small random examples, which are evidence only | 5 s |

[Lean](../../lean-helper-bounds/) proves Theorem 1 and Corollary 2 without these programs.

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
