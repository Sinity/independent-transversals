# Cacti and long subdivisions

Programs for [the paper](../../paper/cacti-and-subdivisions.pdf). They need Python 3.10 or later and no packages.

- `python3 bounds.py` is part of the proof of Theorem 1.1. It has the finite range *b* < 128, the numbers used for *b* ≥ 128, and the triangle in Section 2, all in rational arithmetic. It takes a few seconds.
- `python3 tests.py` tests the lemmas on random systems with at most eight rows. No proof uses it.

The summation at the end of the proof of Theorem 1.4 is also checked in Lean, in [`Chains.lean`](../../lean-two-inequalities/Chains.lean).
