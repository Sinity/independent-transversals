# Deleting one of seven rows

The paper with this title is now part of [*An inequality for deleting one row*](../../paper/deleted-rows.pdf). These programs are still part of its proofs. The numbers of theorems and sections below are those of the earlier paper.

Exact programs for [the paper](../../paper/seven-deletions.pdf). They need Python 3.10 or later and no packages.

- `python3 check.py` checks the certificates in `certificates/`: the ten inequalities for six rows (Theorem 4.1), the eleven for seven rows (Theorems 2.1 and 2.2) and the one for eight rows (Theorem 2.3). It uses integer arithmetic only and takes about thirty seconds. `python3 check.py 7-4100000` checks one of them. The name gives the number of rows and the weight of each row; this one proves 4*Z*₁ + *Z*₂ ≥ 20.
- `python3 vertices.py` has the vertices and values in Table 1, and the 29 vertices in the proof of Theorem 1.2.
- `python3 complete.py` shows that the eleven inequalities and the five open ones in (5.1) would describe seven rows completely, and that none of the five can be omitted. It takes about 40 seconds.

The certificates were found with floating-point linear programming. The search is not part of the proof and is not included.
