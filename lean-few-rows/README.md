# Four, five and six rows, in Lean

Lean 4 proof of the bound in Theorem 1 of the note *Counting independent transversals of up to seven rows* ([PDF](../paper/up-to-seven-rows.pdf)) for *n* = 4, 5, 6 and every *d*. This is a Lake project of its own, separate from the project in the main folder. It uses Lean and Mathlib 4.37.1.

## Statements

[`Check.lean`](Check.lean) contains the statements, written with Mathlib definitions only, and prints the axioms they use. Edges inside a row play no role.

| Lean name | In the note |
|---|---|
| `four_rows`, `five_rows`, `six_rows` | *n* rows of 2*d* labels, every label with at most *d* neighbours in the other rows: at least 2*d*<sup>*n*</sup> independent transversals. |
| `four_weighted_rows`, `five_weighted_rows`, `six_weighted_rows` | The form with weights: independent choices have no two adjacent labels with probability at least 2/2<sup>*n*</sup>. Labels of weight 0 are allowed. |

Not proved here: that only the ring attains the bound, and the case *n* = 7. For these see the note and [`computations/few-rows`](../computations/few-rows/).

The bound for *n* = 4 and *n* = 5 was first proved by BeiningWu. For *n* = 4 there was an earlier Lean proof of the count by science-prince. The note gives the references.

## How it works

The certificates are in the folder `certificates`, with 16, 56 and 306 terms. `scripts/generate.py` writes them as Lean data; its header describes the format. They are other solutions of the same problem as the smaller files `linear_4.json` to `linear_6.json` in [`computations/few-rows`](../computations/few-rows/). Section 5 of the note describes the check. Lean's kernel multiplies out all terms (176, 1,581 and 47,828 products) and compares the coefficients in integers. Neither the data nor the scripts are trusted, and `native_decide` is not used.

## Checking it

    lake exe cache get
    lake build

With Mathlib already compiled, the files of this project took 105 seconds and at most 1.4 GB of memory on our computer, when at most two of the modules `FewRows.Data.Rows6.*` were built at the same time. A plain `lake build` may build more of them at once and need more memory. The build ends with the axiom report of `Check.lean`. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Warnings that the files import Mathlib without the module system have no effect on the proof.

The proof is checked by Lean's own kernel. Independent checkers have not been run on it. It was written by an AI agent, and no person has reviewed it.
