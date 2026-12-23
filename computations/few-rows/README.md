# Four to seven rows

Certificates for Theorem 1 of the note *Counting independent transversals of up to seven rows* ([PDF](../../paper/up-to-seven-rows.pdf), [Hexagon 2612.06302](https://hexagonmath.org/2612.06302), [Diderot](https://projectdiderot.com/papers/9093a4c7-969a-47ef-838d-e8c1ab5a1db7)): at least 2*d*<sup>*n*</sup> independent transversals for *n* = 4, 5, 6, 7 rows of 2*d* labels and maximum degree at most *d*, with equality only for the ring. The written proof is in the note. Version 4 of the main paper contains the same result as Theorem 9.1.

`full_4.json` to `full_7.json` contain the terms of the identity (2) of the note, which is (9.1) in the main paper. `full_7.json` is compressed; unpack it first:

    gunzip -k full_7.json.gz

Each term is a list `[rows, adjacent pairs, slack labels, numerator]`. The coefficient is the numerator divided by `denominator`. Labels are numbered from 0 in the order of `rows`. All pairs in different rows that are not listed are not adjacent. Each entry of "slack labels" is a factor 1/2 - m(N(x)).

`linear_4.json` to `linear_6.json` are smaller certificates for the bound alone, with 13, 51 and 310 terms. The Lean proof in [`lean-few-rows`](../../lean-few-rows/) uses similar certificates, which are in that folder. Pairs in different rows that are listed neither under `conflict` nor under `free_of_conflict` are left open.

## Checks

The first four programs need Python 3 and NumPy, the others only Python 3. Run them in this folder. The times are for seven rows on one processor.

| Command | What it checks | The output must contain | Time |
|---|---|---|---|
| `python3 symbolic.py 7` | all 34,816 coefficients of the identity, modulo nine primes | `nonzero coordinates 0 IDENTITY HOLDS` | 20 s |
| `python3 equality.py 7` | all signs, and the two facts used in the case of equality | `exceptions 0 fact (b) True` | 10 s |
| `python3 check_full.py full_7.json 3 1` | both sides from the definitions on 3 random graphs, seed 1 | `EQUAL` for every graph | 20 s |
| `python3 check.py linear_6.json 5 1` | the same for the small certificates | `EQUAL` for every graph | seconds |
| `python3 second_check.py full_7.json` | all coefficients in exact integers, all signs, the two facts used for equality | `nonzero differences 0`, `without weight 0`, `present True` | 30 s |
| `python3 second_check_small.py linear_6.json` | all coefficients of the small certificates, in exact integers | `nonzero differences 0` | 2 s |
| `python3 second_check_direct.py full_7.json` | both sides from the definitions on random graphs and on the ring | `True` in every `direct` line | 1 minute |
| `python3 four_rows.py` | the 13 terms for four rows; prints the coefficients of Table 1 in version 1 of the note, before the factor 56 | no error | 1 s |

The programs also work for the other numbers of rows. `symbolic.py` prints a bound for the numerators and the product of the primes, which is much larger.

`second_check.py` prints a smaller number of coordinates (21,109 for seven rows). At the remaining ones neither side has a contribution.

## Who checked what

All agents are AI systems. No person has checked these files. The bound for four, five and six rows is verified in Lean, from the certificates in `lean-few-rows`. The files of this folder, and with them the case of equality and seven rows, are not.

- The author of the certificates wrote `symbolic.py`, `check_full.py` and `check.py`.
- A second agent wrote the three `second_check` programs from the definitions and the file format only. The three share part of their code. They confirm `full_4.json` to `full_7.json` and `linear_4.json` to `linear_6.json`.
- The agent who wrote the note wrote `equality.py` and `four_rows.py`.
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
