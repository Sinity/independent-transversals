# Independent transversals under a union condition

Certificates and programs for the paper *Independent transversals under a union condition* ([PDF](../../paper/union-transversals.pdf)). There are *n* rows of *r* labels, with conflicts between labels of different rows, and for every two labels *x*, *y* in conflict |N(*x*) ∪ N(*y*)| ≤ *r*. Conjecture 1.1 says that there are at least *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> independent transversals. The cases *n* = 3, 4, 5 are proved in Lean, with the case of equality ([`lean-three-rows`](../../lean-three-rows/) and [`lean-union`](../../lean-union/)). The programs here check the certificates for *n* = 4 and 5 without Lean. They prove Theorem 3.2, a stronger inequality for all conflict graphs, which is also proved in Lean. Most of the results for all *n* are also proved in `lean-union`; its README lists them.

## The certificates

Every row has weight 1, and m(A) is the weight of a set A of labels. Then the probability of no conflict minus *n*!/*n*<sup>*n*</sup> is a sum of three kinds of terms, identity (3.3) of the paper. Each is a mean over all orders of the rows:

| Name in the files | Four rows | Five rows | Term |
|---|---|---|---|
| `slack` | 1 | 1 | *κ* · E[1(*x* ~ *y*, *x′* ~ *y*) (1 − m(N(*x*) ∪ N(*y*)))], with *κ* = 13/2 and 154/25; *x*, *x′* are labels of one row |
| `squares` | 3 | 4 | E[1(root) φᵀYφ], with Y positive definite. The entries of φ are the functions listed. In each function a term lists a coefficient, the rows of the further labels, and their conflicts. |
| `densities` | 32 | 2,567 | *c* · P(pattern), with *c* > 0 |

Labels are numbered from 0, first the root. `conflicts` and `free_of_conflict` list the pairs that are prescribed; other pairs in different rows are left open. [`four_rows_short_certificate.json`](four_rows_short_certificate.json) contains fractions. In [`five_rows_short_certificate.json`](five_rows_short_certificate.json) all numbers are integers, to be divided by `scale`; `form` is the lower triangle of Y with doubled entries off the diagonal, and a density is a list of its coefficient, rows, conflicts and pairs without conflict.

Version 4 of the paper used two other certificates, with 86 and 847 terms for the union condition. They are correct, but the short ones replace them. They are still available with their programs in [the repository at version 4](https://github.com/Sinity/independent-transversals/tree/4293f894ff01bb1988d4497ebbb50a1d91a897fc/computations/union).

## Checks

These commands check Theorem 3.2 and the examples of Proposition 3.4, which are also proved in Lean, and an example in Section 2. They need only the standard library of Python 3 and use exact arithmetic; only `route_example.py` also evaluates logarithms, with 60 digits. Run them in this folder.

| Command | What it checks | The output must contain | Time |
|---|---|---|---|
| `python3 four_rows_short_check.py four_rows_short_certificate.json` | four rows: the matrices are positive definite, all signs, and all 116 coefficients agree; for equality, that the square of *D*(*x*) can be taken out | `that differ 0` and `PROVED` | 1 s |
| `python3 five_rows_short_check.py five_rows_short_certificate.json` | the same for five rows, with 1,518 coefficients and the square of *D*(*x*) + *D*(*x′*) | `that differ 0` and `PROVED` | 5 s |
| `python3 proposition_3_4.py` | Proposition 3.4: the analogue of (3.2) is false for *n* = 10 to 16 | `all inequalities are false` | 1 s |
| `python3 route_example.py` | the example with 59,960 rows in Section 2, for which inequality (2.1) is false; this is not in Lean | `OK: p < 0.201` | 1 s |
| `python3 hd3_check.py` | Theorem 3.6 for three rows: the 62 terms of [`hd3_certificate.json`](hd3_certificate.json), all coefficients, and the rank 94 for the case of equality; this is not in Lean | `RESULT: certificate verified` | 9 s |

## Who checked what

All agents are AI systems. No person has checked these files.

- One agent found the certificate for four rows and wrote `four_rows_short_check.py`. A further agent confirmed it with an exact program of its own, which is not included here.
- Another agent found the certificate for five rows and proved both cases in Lean. The further agent confirmed this certificate too, with an exact program of its own, which is not included here.
- The agent who wrote the paper wrote `five_rows_short_check.py`. It follows `four_rows_short_check.py` and shares no code with the Lean project or its script.
- The agent who proved Proposition 3.4 in Lean found the present examples; the one for 11 rows is from version 5 of the paper. The agent who wrote the paper wrote `proposition_3_4.py`.
- One agent found the example with 59,960 rows, and another confirmed it with a program of its own, which is not included here. The agent who wrote the paper wrote `route_example.py`, with the weights of the first.

## Tests of the written proofs

The programs in `tests` are not part of any proof. They run the steps of the written proofs on small random cases, or look for counterexamples to the open questions. No violation and no counterexample was found. Run them in the folder `tests`.

| Command | Part of the paper | Arithmetic | The output must contain | Time |
|---|---|---|---|---|
| `python3 theorem_2_1.py` | Theorem 2.1 and the capacity step in its proof | exact | `no violation` | 1 s |
| `python3 three_rows.py 1` | Section 3.1 | exact | `all assertions hold` | 40 s |
| `python3 theorem_3_5.py` | Theorem 3.5, all identities and bounds in the proof | exact | `no violation` | 45 s |
| `python3 test_steps.py` | Theorems 2.2 and 3.6 | floating point for 2.2, exact for 3.6 | no error; all printed quotients at least 1 | 6 s |
| `python3 search_stop.py 1` | Section 4, the search | exact | `no violation` | 50 s |
| `python3 search_stop_fixed_labels.py 1 30` | Section 4, the search as it is used in Section 5 | exact | `all assertions held` | 30 s |
| `python3 section_6.py` | Theorems 6.1 and 6.2(b) | exact | `no violation` | 65 s |
| `python3 constructive_proof.py 1 30` | Theorem 6.1, the [constructive proof](constructive-proof.md) for equal weights | exact | `all assertions held` | 30 s |
| `python3 theorem_6_3.py 30 1` | Theorem 6.3, two row sizes | exact | no error; largest f(Y) at most 0 | 30 s |
| `python3 theorem_6_3_direct.py` | Theorem 6.3, any row sizes | exact | `no violation` | 45 s |
| `python3 section_7.py` | Theorems 7.1 and 7.2 | floating point | `no violation` | 25 s |
| `python3 theorem_7_3.py` | Theorem 7.3 | exact | `no violation` | 15 s |
| `python3 section_8.py` | Theorems 8.1 and 8.2 | exact | `no violation` | 5 s |
| `python3 question_9_4.py` | Question 9.4, random graphs | floating point | `failures 0` twice | 90 s |
| `python3 question_9_4_sat.py K 2 3 60 4,4,3/4,3,3` | Question 9.4, partial search | SAT solver | no `COUNTEREXAMPLE` | 3 s |
| `python3 question_9_5.py 40` | Question 9.5, random graphs | floating point | `no violation` | 40 s |
| `g++ -O2 -std=c++20 question_9_5_search.cpp -o search95`, then `./search95 1 20 3 3` | Question 9.5, search for bad graphs | floating point | `no violation` | 20 s |
| `python3 question_9_6.py 60 1` | Question 9.6 | exact | `violations 0` in every line | 60 s |
| `g++ -O2 -std=c++20 -march=native search.cpp -o search`, then `./search 4 4 4 0 7 20 1 0.3` | Conjecture 1.1, simulated annealing | exact counts | no `COUNTEREXAMPLE` | 20 s |

`section_7.py` and `question_9_4.py` need NumPy and SciPy, `question_9_5.py` NumPy, `question_9_4_sat.py` the SAT solver CaDiCaL (program `cadical`), and the two C++ programs a C++20 compiler. The number of graphs given in the paper for Question 9.6 comes from longer runs. The probabilities in Section 5 were not simulated.

## Values found by the search for counterexamples

These are the runs of `search.cpp` mentioned in Section 2. The counts are exact. The minima come from simulated annealing, so they are upper bounds for the true minima. In all 37 runs the smallest graph found is a disjoint union of cliques, for which the bound is proved (Theorem 2.1).

All kinds of starts mixed, 15 to 55 seconds for each case. Each entry is the least count found / the bound of Conjecture 1.1.

| *n* | *r* labels in each row | *k* labels in each row, with integer weights of sum *D* |
|---|---|---|
| 3 | *r* = 3: 6/6; 6: 48/48; 7: 79/76.2; 8: 116/113.8 | *k* = 4, *D* = 12: 384/384; *k* = 5, *D* = 12: 384/384 |
| 4 | *r* = 3: 9/7.6; 4: 24/24; 5: 65/58.6; 6: 130/121.5 | *k* = 4, *D* = 12: 1944/1944; *k* = 5, *D* = 12: 2016/1944 |
| 5 | *r* = 3: 12/9.3; 4: 44/39.3; 5: 120/120 | *k* = 4, *D* = 12: 10692/9555; *k* = 5, *D* = 10: 3840/3840 |
| 6 | *r* = 3: 17/11.3; 4: 80/63.2; 5: 265/241.1; 6: 720/720 (clique starts only) | *k* = 4, *D* = 12: 58320/46080 |

Except in the two weighted cases with *n* = 3, no run improved on its best starting graph. So the search found nothing below the cliques, but it did not explore far from them.

Each kind of start alone, 12 seconds each. Least count found:

| *n*, *r* | ring | ring minus some conflicts | Latin square | cliques and ring | pieces | cliques |
|---|---|---|---|---|---|---|
| 4, 4 | 28 | 28 | 28 | 28 | 28 | 24 |
| 5, 4 | 60 | 56 | 52 | 52 | 48 | 44 |
| 5, 5 | 180 | 183 | 169 | 156 | 156 | 120 |

All 15 runs with other starts also ended in a disjoint union of cliques, though not in the best one. The rows are few and short, and the search is not exhaustive for any size.

## How the certificates were found

A semidefinite program in floating point gave approximate solutions. These were rounded, and the identity was then solved exactly in fractions. The programs for this are not included, because no check depends on them.
