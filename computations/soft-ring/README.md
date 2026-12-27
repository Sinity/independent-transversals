# The ring bound for soft conflicts up to strength 18/25

Programs for [`paper/soft-ring.pdf`](../../paper/soft-ring.pdf). Python 3 only, no dependencies.

| Program | Role | Time |
|---|---|---|
| `soft_certificate.py` | Part of the proofs of Theorem 1 (first part) and Theorem 5 (second part). Exact interval arithmetic with integers and outward rounding. It proves that every cell is early or late (conditions (10), (14), (16)) and integrates the bounds (13) and (18). With the argument `1` or `2` it runs only that part. | 3 s and about 1 min |
| `reversal.py` | Part of the proof of Theorem 3. Builds the graph with 456 rows, checks all degrees and counts exactly. | 1 s |
| `soft_stress.py SEED COUNT` | Evidence only. Compares the lemmas and Theorem 1 with complete enumeration on random and nearly extremal systems, in floating point. | 1500 systems: 10 s |
