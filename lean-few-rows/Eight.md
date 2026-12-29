# Eight rows, in Lean

Lean 4 proof of Theorem 1.7 of the paper *Counting independent transversals: maximum degree two, or at most eight rows* ([PDF](../paper/degree-two-or-seven-rows.pdf)), with the case of equality. It extends the proof for [four to seven rows](README.md).

## Statements

[`EightBKO.lean`](EightBKO.lean) states both results with Mathlib definitions only. Edges inside a row play no role.

| Lean name | Statement |
|---|---|
| `weighted_eight_bko` | Eight finite rows with nonnegative weights of sum 1, and every label has neighbours of total weight at most 1/2 in the other rows. Draw one label from every row, independently. The probability *p* that no two of them are adjacent satisfies 128*p* ≥ 1. Equality holds if and only if the labels of positive weight form a ring with halves of weight 1/2. |
| `counting_eight_bko` | Eight rows of 2*d* labels, *d* > 0, and every label has at most *d* neighbours in the other rows. There are at least 2*d*<sup>8</sup> independent transversals, and exactly 2*d*<sup>8</sup> if and only if the graph is the ring with halves of *d* labels. |

[`CheckEight.lean`](CheckEight.lean) has the same results in the form of `Check.lean`: `eight_rows`, `eight_rows_eq_iff`, `eight_weighted_rows` and `eight_weighted_rows_eq_iff`, and `eight_weighted_rows_support_eq_iff` for weights that may be 0. `eight_rows` also holds for *d* = 0.

**Not in Lean:** the quantitative remainder (11.7) of the paper and Lemma 11.5. They have a written proof with an [integer check](../computations/few-rows/eight/), which uses another certificate.

## How it works

`certificates/rows8.gz` is a text file with integers. Its first line is the common denominator *D* = 135107988821114880. Every other line belongs to a pattern *H* on five, six or seven labels and has four parts:

1. the pattern, one digit for each pair of labels *i* < *j*, by increasing *j* and then increasing *i*: 2 for the same row, 1 for a conflict, 0 for neither;
2. the labels with a retained factor, counted from 0: two for five labels (possibly the same label twice), one for six and none for seven (written `-`);
3. an integer for every label, the multiple of the term with one more factor at this label;
4. an integer for every row of *H*, the multiplier for the patterns with one more label in this row.

A factor is 1 − 2*m*, where *m* is the weight of the neighbours of a label. The scripts rescale it to 1/2 − *m* for Lean. To add one label to a pattern means to sum over all patterns with one more label. The proof does this three times, from five labels to eight. The terms with a further factor on the longer patterns must cover what remains. At eight labels only the bound itself is left.

| Step | Patterns | Additions, with those from the next patterns | Tables | Coefficients |
|---|---:|---:|---:|---:|
| 5 → 6 labels | 351 | 21,344 | 1 | 9,617 |
| 6 → 7 labels | 2,286 | 303,043 | 1 | 105,627 |
| 7 → 8 labels | 10,081 | 2,759,873 | 22 | 809,807 |

The kernel makes these 3,084,260 additions with integers and then checks that no coefficient is negative. For the case of equality one term gives that all neighbour weights are 1/2, and six patterns with positive coefficients exclude everything but the ring.

| File | Content |
|---|---|
| `FewRows/Eight/PatternChecker.lean` | the check, for the kernel |
| `FewRows/Eight/PatternSoundness.lean`, `PatternBound.lean` | what the check means, and the bound from the three steps |
| `FewRows/Eight/Ring.lean`, `Support.lean`, `PatternEquality.lean` | the case of equality, and labels of weight 0 |
| `FewRows/Eight/Data/Chunks.lean`, `Layer.lean` | a table from parts that are checked separately |
| `FewRows/Eight/Data/Fast.lean`, `Packed.lean` | the same check in a form that the kernel evaluates faster, with a proof that both agree, and shorter data |
| `FewRows/Eight/Data/Compact/` | the data, 2,744 files with 170 MB. A script writes them; they are not in the repository |

Neither the certificate nor the scripts are trusted. If one of them were wrong, a file would not compile. `native_decide` is not used.

## Checking it

Python 3, GNU `g++` with C++20, Lean and Mathlib 4.37.1. In this folder run

    lake exe cache get
    bash scripts/eight.sh

The script writes the data, builds the project and prints the axioms of all theorems. If it is interrupted, start it again. `JOBS` sets the number of files built at the same time, 4 by default.

With Mathlib already compiled this took 19 minutes on a cloud machine with four processor cores, or 73 minutes of processor time. No process used more than 2.5 GB of memory, and all of them together at most 4.7 GB. The data and compiled files take 2.8 GB of disk, and Mathlib 8.3 GB.

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. Two other kernels, con-ron and NanoDa, have accepted both theorems of `EightBKO.lean` with their complete proofs. con-ron also compared the statements with [`EightChallenge.lean`](EightChallenge.lean), which imports only Mathlib.

The proof was developed by OpenAI Codex and Anthropic Claude under Sinity's direction. No person has reviewed it.
