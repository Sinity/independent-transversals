# The ring bound for soft conflicts

The paper with this title is now part of [*The ring minimizes weighted sums*](../../paper/ring-sums.pdf). The numbers of theorems and sections below are those of the earlier paper.

Programs for [`paper/soft-ring.pdf`](../../paper/soft-ring.pdf). Python 3 only, no dependencies.

| Program | Role | Time |
|---|---|---|
| `soft_certificate.py` | Part of the proofs of Theorem 1.1 (first part) and Theorem 1.5 (second part). Exact interval arithmetic with integers and outward rounding. It proves that every cell is early or late and integrates the bounds (19) and (24). With the argument `1` or `2` it runs only that part. | 3 s and about 1 min |
| `reversal.py` | Part of the proof of Theorem 9.1. Builds the graph with 456 rows, checks all degrees and counts exactly. | 1 s |
| `soft_stress.py SEED COUNT` | Evidence only. Compares the lemmas and Theorem 1.1 with complete enumeration on random and nearly extremal systems, in floating point. | 1500 systems: 10 s |

`bash replay.sh` runs all three and checks their results in about one minute.
