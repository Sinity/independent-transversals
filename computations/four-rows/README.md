# Four rows: stability of the ring

The paper with this title is now Section 10 of [*Counting independent transversals: maximum degree two, or at most eight rows*](../../paper/degree-two-or-seven-rows.pdf). The numbers of theorems and sections below are those of the earlier paper.

Exact checks for [the paper](../../paper/four-rows.pdf). They need Python 3.10 or later and no packages, and take about two seconds.

`python3 check.py` checks

- Lemma 2.1 for all 64 graphs on four labels,
- every numbered step of the proof on 1500 random weighted systems, in rational arithmetic (a test, not part of the proof),
- Example 1.3, which shows that the coefficient of the new term cannot be larger than 1, for six values of *t*. All quantities are polynomials in *t* of degree at most 4, so this is enough.
