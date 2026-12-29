# Four to seven rows

For **eight rows**, see the [standalone data and checker](eight/). Theorem 1.7 has a written, computer-assisted proof here and a [Lean proof](../../lean-few-rows/Eight.md) from another certificate. The rest of this page concerns only four to seven rows.

Certificates for Theorem 1.2 of the paper *Counting independent transversals: maximum degree two, or at most eight rows* ([PDF](../../paper/degree-two-or-seven-rows.pdf), [Hexagon 2612.06302](https://hexagonmath.org/2612.06302)), called the note below: at least 2*d*<sup>*n*</sup> independent transversals for *n* = 4, 5, 6, 7 rows of 2*d* labels and maximum degree at most *d*, with equality only for the ring. The written proof is in the note. [Version 13](../../paper/independent-transversals-v13.pdf) of the main paper contains the same result as Theorem 9.1.

For four to six rows, `full_4.json` to `full_6.json` give the terms of (7.1) in the note, numbered (9.1) in version 13 of the main paper. For seven rows, Table 4 and Section 9 use the expansion of `compact_7_equality.json`. To reproduce that expansion, follow the commands below the table of checks in a fresh copy of this folder. To check the earlier seven-row identity instead, unpack it with

    gunzip -k full_7.json.gz

Each term is a list `[rows, adjacent pairs, slack labels, numerator]`. The coefficient is the numerator divided by `denominator`. Labels are numbered from 0 in the order of `rows`. All pairs in different rows that are not listed are not adjacent. Each entry of "slack labels" is a factor 1/2 - m(N(x)).

`compact_7_equality.json` is a shorter certificate for seven rows, and the note uses it (end of Section 7). It gives the bound and the case of equality. It contains the 652 terms with slack labels and 6,978 multipliers for row equations, `[rows, adjacent pairs, row j, multiplier]`. The coefficients of the other terms are computed from these. Table 4 counts 41,576 unmarked terms, 601 with one factor and 51 with two. The older file `full_7.json.gz` has the same number of unmarked terms but 3,880 with one factor and 374 with two. The compact expansion uses the same format as the older file.

`linear_4.json` to `linear_6.json` are smaller certificates for the bound alone, with 13, 51 and 310 terms. The Lean proof in [`lean-few-rows`](../../lean-few-rows/) uses similar certificates, which are in that folder. Pairs in different rows that are listed neither under `conflict` nor under `free_of_conflict` are left open.

## Checks

The programs `symbolic.py`, `equality.py`, `check_full.py`, `check.py` and `check_compact.py` need Python 3 and NumPy, the others only Python 3. Run them in this folder. The times are for seven rows on one processor.

| Command | What it checks | The output must contain | Time |
|---|---|---|---|
| `python3 symbolic.py 7` | all 34,816 coefficients of the identity, modulo nine primes | `nonzero coordinates 0 IDENTITY HOLDS` | 20 s |
| `python3 equality.py 7` | all signs, and the two facts used in the case of equality | `exceptions 0 fact (b) True` | 10 s |
| `python3 check_full.py full_7.json 3 1` | both sides from the definitions on 3 random graphs, seed 1 | `EQUAL` for every graph | 20 s |
| `python3 check.py linear_6.json 5 1` | the same for the small certificates | `EQUAL` for every graph | seconds |
| `python3 second_check.py full_7.json` | all coefficients in exact integers, all signs, the two facts used for equality | `nonzero differences 0`, `without weight 0`, `present True` | 30 s |
| `python3 second_check_small.py linear_6.json` | all coefficients of the small certificates, in exact integers | `nonzero differences 0` | 2 s |
| `python3 second_check_direct.py full_7.json` | both sides from the definitions on random graphs and on the ring | `True` in every `direct` line | 1 minute |
| `python3 check_compact.py compact_7_equality.json` | the shorter certificate, in integers | `zero 218 negative 0 VALID` | 5 s |
| `python3 second_check_compact.py compact_7_equality.json` | the same, a separate program; also compares the written-out identity | `ring patterns 218 with weight 0`, `nonzero differences 0` | 30 s |
| `python3 five_rows_graphs.py` | the inequality for graphs on five points in Section 6.2 of the note | `violations 0` | 1 s |
| `python3 four_rows.py` | the 13 terms for four rows; prints the coefficients of Table 1 in version 1 of the note, before the factor 56 | no error | 1 s |

For four to six rows use the corresponding full files with `symbolic.py` and `second_check.py`. `symbolic.py` prints a bound for the numerators and the product of the primes, which is much larger.

`python3 check_compact.py compact_7_equality.json OUT.json` writes the shorter certificate out in the format of `full_7.json`. The programs `symbolic.py`, `equality.py` and `second_check.py` also accept it. The proof of equality for seven rows in the note uses the output of the last two for this file. The first two read the file named `full_7.json`. Use a fresh copy of the folder without unpacking the older file.

    python3 check_compact.py compact_7_equality.json full_7.json
    python3 symbolic.py 7
    python3 equality.py 7
    python3 second_check.py full_7.json

`second_check.py` prints a smaller number of coordinates (21,109 for the older file after decompression, 21,108 for the compact expansion). At the remaining ones neither side has a contribution.

## Who checked what

All agents are AI systems. No person has checked these files. For four to seven rows the bound and the case of equality are verified in Lean, from the certificates in `lean-few-rows`. For seven rows this is the file `compact_7_equality.json`. The other files of this folder are not used there.

- The author of the certificates wrote `symbolic.py`, `check_full.py`, `check.py` and `check_compact.py`.
- A second agent wrote the four `second_check` programs from the definitions and the file format only. They share part of their code. They confirm `compact_7_equality.json`, `full_4.json` to `full_7.json` and `linear_4.json` to `linear_6.json`.
- The agent who wrote the note wrote `equality.py`, `four_rows.py` and `five_rows_graphs.py`.
- A further agent checked the 13 terms and Table 1 in version 1 of the note by hand calculation.

## How the certificates were found

The folder `search` needs NumPy and SciPy. The programs `margin.py` and `cheap.py` work in floating point. `round.py` and `exact.py` round their results, repair the identity and check it in exact arithmetic. For seven rows the search needs about 1.4 GB of memory and half an hour.

    export PYTHONPATH=. TMPDIR=/path/to/scratch    # intermediate files go to $TMPDIR/seven
    cd search
    python3 xform.py 7 2
    python3 margin.py 7 2 c51
    python3 explore/price.py 7 2 c51 2
    python3 margin.py 7 2 c51+500
    python3 round.py 7 2 c51+500 40

`compact_7_equality.json` comes from the same linear programme, restricted to its 652 terms with slack labels. Its small denominator, 2^18, was found by lattice reduction of the equations that belong to the patterns of the ring. The programs for these steps are not in this folder; the checks above do not depend on them.
