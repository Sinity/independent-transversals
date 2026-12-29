# Four to seven rows, in Lean

Lean 4 proof of Theorem 1.2 of the paper *Counting independent transversals: maximum degree two, or at most eight rows* ([PDF](../paper/degree-two-or-seven-rows.pdf)) for *n* = 4, 5, 6, 7 and every positive integer *d*, including the case of equality. This is a Lake project of its own, separate from the project in the main folder. It uses Lean and Mathlib 4.37.1.

The project also has a Lean proof of Theorem 1.7, for eight rows, from a certificate of its own. Its data are not in the repository; a script writes them. See [Eight.md](Eight.md). The rest of this page concerns four to seven rows.

## Statements

[`Check.lean`](Check.lean) contains the statements, written with Mathlib definitions only, and prints the axioms they use. [`FewRowsChallenge.lean`](FewRowsChallenge.lean) repeats them without proofs, and [`comparator.json`](comparator.json) is the configuration with which Comparator compares the two files. Edges inside a row play no role.

| Lean name | In the paper |
|---|---|
| `four_rows`, `five_rows`, `six_rows`, `seven_rows` | *n* rows of 2*d* labels, every label with at most *d* neighbours in the other rows: at least 2*d*<sup>*n*</sup> independent transversals. |
| `four_weighted_rows`, `five_weighted_rows`, `six_weighted_rows`, `seven_weighted_rows` | The form with weights: independent choices have no two adjacent labels with probability at least 2/2<sup>*n*</sup>. Labels of weight 0 are allowed. |
| `four_rows_eq_iff`, `five_rows_eq_iff`, `six_rows_eq_iff`, `seven_rows_eq_iff` | For *d* > 0 there are exactly 2*d*<sup>*n*</sup> independent transversals if and only if the graph is the ring, defined in `IsRing`, with halves of *d* labels. |
| `four_weighted_rows_eq_iff`, `five_weighted_rows_eq_iff`, `six_weighted_rows_eq_iff`, `seven_weighted_rows_eq_iff` | The same with positive weights: probability exactly 2/2<sup>*n*</sup> if and only if the graph is a ring with halves of weight 1/2. |

The bound for *n* = 4 and *n* = 5 was first proved by BeiningWu, and the case of equality for both by science-prince. For *n* = 4 there was an earlier Lean proof of the count by science-prince. The note gives the references.

## How it works

The certificates are in the folder `certificates`. Section 8 of the paper describes the check. Lean's kernel makes the whole calculation in integers. Neither the data nor the scripts are trusted, and `native_decide` is not used.

**Four, five and six rows.** The certificates have 16, 56 and 306 terms. `scripts/generate.py` writes them as Lean data; its header describes the format. They are other solutions of the same problem as the smaller files `linear_4.json` to `linear_6.json` in [`computations/few-rows`](../computations/few-rows/). The kernel multiplies out all terms (176, 1,581 and 47,828 products) and compares the coefficients. In the case of equality every term of the certificate vanishes. Three terms, and a fourth for six rows, are enough to show that the graph is a ring; see `FewRows/Equality.lean` and `FewRows/Ring.lean`.

**Seven rows.** The certificate `rows7.json` is the file `compact_7_equality.json` in [`computations/few-rows`](../computations/few-rows/): 652 terms, and multipliers for 6,978 equations between the probabilities of the patterns on seven labels. `scripts/generate_patterns.py` writes it as Lean data, 15 MB of text in `FewRows/Data/Rows7`. The kernel subtracts all of them from the bound, in 72 parts across the 70 files `Piece*.lean` in `FewRows/Data/Rows7` and checks that no pattern has a negative coefficient at the end. The 51 terms with two factors are handled first, in `Pairs.lean`. In all there are 316,271 additions for 41,794 patterns. `FewRows/PatternSoundness.lean` proves what the calculation means, and `FewRows/PatternBound.lean` gets the bound from it. For the case of equality `FewRows/PatternEquality.lean` uses one term and five patterns with positive coefficients.

## Checking it

    lake exe cache get
    lake build

With Mathlib already compiled, the files of this project took 19 minutes and at most 3.4 GB of memory on our computer, when at most two of the large modules `FewRows.Data.Rows6.*` were built at the same time and the files `Piece*.lean` had no other large modules beside them. A plain `lake build` may build more modules at once and need more memory. The build ends with the axiom report of `Check.lean`. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The proof is checked by Lean's own kernel. The independent checkers NanoDa and con-ron accepted all 16 theorems in `Check.lean`, and so did Comparator with Lean's own kernel. The proof was written by an AI agent, and no person has reviewed it.
