# Eight rows need three marked rows

The paper with this title is now part of Section 11 of [*Counting independent transversals: maximum degree two, or at most seven rows*](../../paper/degree-two-or-seven-rows.pdf). Since its publication Lean has proved both theorems, in [`lean-three-marked-rows`](../../lean-three-marked-rows/). The numbers of theorems and sections below are those of the earlier paper.

Exact programs for [the paper](../../paper/three-marked-rows.pdf). They need Python 3.10 or later and no packages.

- `python3 profiles.py` goes through all 114 patterns without conflicts of cost at most eight, for Lemma 2.1. It also evaluates formula (3.1) and finds the numbers of marked rows in Section 3.
- `python3 identity.py` checks the 19 terms in `identity.txt` on all 75 half-row matchings with eight rows, for Theorem 1.2, and the system in Section 4 for which the identity fails.

The programs take about ten seconds together. Nothing here is verified in Lean. The question whether eight rows always have $F\ge2$ remains open.
