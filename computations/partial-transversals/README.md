# Checks for *Partial independent transversals and the ring*

The paper with this title is now part of [*The ring minimizes weighted sums*](../../paper/ring-sums.pdf). The numbers of theorems and sections below are those of the earlier paper.

Python 3, standard library only. Paper: [`paper/partial-transversals.pdf`](../../paper/partial-transversals.pdf).

- `constants.py` (about 2 seconds) proves the numerical statements in Sections 3 and 5 to 7, including the table of integrals, with rational numbers and outward rounding. The proofs depend on it.
- `same_size.py` (about 1 second) proves the numerical statements in Section 8 with rational numbers; the proof of Theorem 5 depends on them. It also compares the rows of 255 small systems with the ring of the same size, and tests the three-row inequality at 7200 points. These tests are evidence only.
- `small_cases.py` (about 1 second) compares 1998 random or nearly extremal cases with the ring by complete enumeration and exact fractions, and prints the values for Figure 1. It is evidence, not part of the proofs.
