# Eight rows · programs

These files cover the restricted identity and a necessary condition on certificates. The [unrestricted eight-row check](../few-rows/eight/) for Theorem 1.7 uses a different identity. The gain 3*U*/7 in Corollary 11.3 uses the hypotheses of Theorem 1.6.

For Sections 11.3 and 11.4 of [*Counting independent transversals: maximum degree two, or at most eight rows*](../../paper/degree-two-or-seven-rows.pdf). Python 3.10 or later, standard library only, exact arithmetic. Each program ends with `ALL OK` or stops at a failed assertion.

- `python3 eight_rows.py`: Theorem 1.6. It multiplies out the 9,240 terms in `eight_rows.json.gz` and compares 9,270 coefficients in exact integers. It also checks the numbers of factors and rows, the coefficient used in Corollary 11.3, and α = γ = 0, β = 1836. It takes about one minute. `python3 eight_rows.py mutate` changes one coefficient and must fail.
- `python3 marks.py`: the finite sums in the proof of Theorem 11.4 and Table 7, from the definition of the terms. It takes a few seconds.

`eight_rows.json.gz` was found by linear programming in floating point and corrected to an exact solution. How it was found plays no role in the check.

The programs for the other sections are in [`computations/degree-two`](../degree-two), [`computations/few-rows`](../few-rows), [`computations/four-rows`](../four-rows) and [`computations/three-marked-rows`](../three-marked-rows).
