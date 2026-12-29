# Cacti and long subdivisions

The paper on cacti and subdivisions is now part of [*An inequality for deleting one row*](../../paper/deleted-rows.pdf). The new paper has a stronger theorem for one cycle, with the cases of equality and with [other programs](../deleted-rows/), and does not need `bounds.py`. The numbers of theorems and sections below are those of the earlier paper.

Programs for [the paper](../../paper/cacti-and-subdivisions.pdf). They need Python 3.10 or later and no packages.

- `python3 bounds.py` is part of the proof of Theorem 1.1. It has the finite range *b* < 128, the numbers used for *b* ≥ 128, and the triangle in Section 2, all in rational arithmetic. It takes a few seconds.
- `python3 tests.py` tests the lemmas on random systems with at most eight rows. No proof uses it.

The summation at the end of the proof of Theorem 1.4 is also checked in Lean, in [`Chains.lean`](../../lean-two-inequalities/Chains.lean).
