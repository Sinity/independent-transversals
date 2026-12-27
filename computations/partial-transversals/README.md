# Checks for *Partial independent transversals and the ring*

Python 3, standard library only. Paper: [`paper/partial-transversals.pdf`](../../paper/partial-transversals.pdf).

- `constants.py` (about 2 seconds) proves the numerical statements in Sections 3 and 5 to 7, including the table of integrals, with rational numbers and outward rounding. The proofs depend on it.
- `small_cases.py` (about 1 second) compares 1998 random or nearly extremal cases with the ring by complete enumeration and exact fractions, and prints the values for Figure 1. It is evidence, not part of the proofs.
