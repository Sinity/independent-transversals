# Partial independent transversals of a fixed size

The paper with this title is now part of [*The ring minimizes weighted sums*](../../paper/ring-sums.pdf). The numbers of theorems and sections below are those of the earlier paper.

Programs for [`paper/partial-counts.pdf`](../../paper/partial-counts.pdf). Python 3 only, except for `six.py`, which needs SymPy.

| Program | Role | Time |
|---|---|---|
| `certificate.py`, with `contour.py` | Part of the proofs of Theorems 1 and 3. Exact fractions, and integers rounded in the safe direction. | 5 s |
| `six_certificate.py` | Part of the proof of Theorem 2, six and seven rows. Verifies the two identities in `six-of-six.json.gz` and `six-of-seven.json.gz` in integers, and checks that a changed coefficient is noticed. | 7 s |
| `six.py` | Part of the proof of Theorem 2, eight rows or more: a table of graphs on four vertices and three polynomials. | 1 s |
| `stress.py SEED COUNT` | Evidence only. Compares the lemmas and theorems with complete enumeration on random systems, in floating point. | 2500 systems: 15 s |

In the two JSON files a term is a list of the rows of the slots, the edges, the marked slots and the numerator of the coefficient.
