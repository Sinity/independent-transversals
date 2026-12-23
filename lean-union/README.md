# Four rows, equal rows and two rows, in Lean

Lean 4 proofs for the paper *Independent transversals under a union condition* ([PDF](../paper/union-transversals.pdf)). This is a Lake project of its own, separate from the project in the main folder and from [`lean-three-rows`](../lean-three-rows/), which contains the case *n* = 3. It uses Lean and Mathlib 4.37.1.

There are *n* rows of labels and conflicts between labels of different rows. The *union condition* says that for every two labels *x*, *y* in conflict, the labels in conflict with *x* or with *y* have total weight at most 1 (or that there are at most *r* of them, if every row has *r* labels).

## Statements

[`CheckFourRows.lean`](CheckFourRows.lean) and [`CheckEqualRows.lean`](CheckEqualRows.lean) contain the statements, written with Mathlib definitions only, and print the axioms they use.

| Lean name | In the paper |
|---|---|
| `four_rows` | Theorem 1.2 for *n* = 4, the bound: at least 3*r*⁴/32 independent transversals. |
| `four_weighted_rows` | The weighted form: independent choices have no conflict with probability at least 3/32. Labels of weight 0 are allowed. |
| `capacity` | Theorem 7.1, first form: a lower bound for the weighted number of independent sets of *n* vertices. |
| `entropy` | Theorem 7.1, second form: a random independent set of *n* vertices with prescribed probabilities and large entropy. |
| `equal_rows_entropy` | The entropy form of the conjecture for *n* equal rows. |
| `equal_rows`, `equal_rows_weighted` | The bounds *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> and *n*!/*n*<sup>*n*</sup> for *n* equal rows. |
| `two_rows` | Theorem 7.2: for two rows a random independent transversal with the prescribed probabilities, density ρ with E ρ² ≤ 2, and relative entropy at most log 2. |
| `two_rows_sharp` | The constant log 2 is best possible. |

Not proved here: the case of equality for four rows, the case *n* = 5, and the other results of the paper. For the first two see [`computations/union`](../computations/union/).

## How it works

`FourRows` checks the certificate [`four_rows_short_certificate.json`](../computations/union/four_rows_short_certificate.json), which `scripts/generate.py` writes as Lean data. This is the certificate behind inequality (3.3) of the paper. The Lean proof assumes the union condition and derives the bound 3/32; inequality (3.3) for all graphs is not stated in Lean. Lean's kernel multiplies out all terms and compares the coefficients in integers. Neither the data nor the script is trusted, and `native_decide` is not used.

`EqualRows` follows the proofs of Theorems 7.1 and 7.2 in the paper.

## Checking it

    lake exe cache get
    lake build

The build ends with the axiom reports. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Warnings that some files import Mathlib without the module system have no effect on the proofs.

The proofs are checked by Lean's own kernel. Independent checkers have not been run on them. They were written by AI agents, and no person has reviewed them.
