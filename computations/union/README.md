# Independent transversals under a union condition

Certificates and programs for the paper *Independent transversals under a union condition* ([PDF](../../paper/union-transversals.pdf)). There are *n* rows of *r* labels, with conflicts between labels of different rows, and for every two labels *x*, *y* in conflict |N(*x*) ∪ N(*y*)| ≤ *r*. Conjecture 1.1 says that there are at least *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> independent transversals. The case *n* = 3 has a written proof and a proof in Lean ([`lean-three-rows`](../../lean-three-rows/)). The case *n* = 4 is also proved in Lean, with the case of equality, from `four_rows_short_certificate.json` ([`lean-union`](../../lean-union/)). **The case *n* = 5 rests on `five_rows_certificate.json`**, which is not verified in Lean. Most of the results for all *n* are also proved in `lean-union`; its README lists them.

## The certificates

The files contain the terms of identity (3.2) of the paper. Every row has weight 1, and m(A) is the weight of a set A of labels. Then the probability of no conflict minus *n*!/*n*<sup>*n*</sup> is a sum of three kinds of terms. Each is a mean over all orders of the rows:

| `four_rows_certificate.json` | `five_rows_certificate.json` | Term |
|---|---|---|
| `squares` (2) | `squares` (3) | E[1(root) φᵀYφ], with Y positive semidefinite. The entries of φ are the conditional probabilities of the patterns listed under `flags`. |
| `union` (86) | `slack` (847) | *c* · E[1(pattern) (1 − m(N(*x*) ∪ N(*y*)))], with *c* > 0 |
| `rest` (119) | `densities` (1,837) | *c* · P(pattern), with *c* > 0 |

A pattern is written `[rows, conflicts]`: the row of each label, and the pairs of labels in conflict. Labels are numbered from 0. All other pairs of labels in different rows are not in conflict. In `union` and `slack` the pattern is followed by the pair *x*, *y* and the coefficient *c*, in `rest` and `densities` by *c*. In `squares`, `rows` and `conflicts` describe the root. A flag lists the rows of the further labels and their conflicts with the root and with each other.

For four rows the matrix Y is given in fractions. For five rows Y = KᵀZK / `scale` with integer matrices K and Z, and `R` is a factor that proves Z positive definite: the lower triangles of Z and R are listed, and Z / `scale` − RRᵀ / 2<sup>80</sup> is diagonally dominant with a positive diagonal.

`four_rows_short_certificate.json` is a smaller certificate. It proves the stronger inequality (3.3) and is used for the case of equality for four rows. Here `slack` is the only term with the union condition, `squares` contains three positive definite matrices `Y` with their functions, and `densities` contains 32 patterns on at most five labels. In this file `conflicts` and `free_of_conflict` list the pairs that are prescribed; other pairs in different rows are left open. In a function, each term lists a coefficient, the rows of the further labels, and their conflicts.

## Checks

These commands check everything in the proofs of Theorem 1.2 for *n* = 4, 5 and of (3.3) that is not written out in the paper. They use exact arithmetic. Run them in this folder with Python 3; the programs for five rows and `equality_check.py` need NumPy. The times are for one processor.

| Command | What it checks | The output must contain | Time |
|---|---|---|---|
| `python3 symbolic_check.py four_rows_certificate.json` | four rows: the matrices are positive semidefinite, and all 116 coefficients of (3.2) agree | `coefficients that differ 0`; `None` only in the words `None = not PSD` | 2 s |
| `python3 four_rows_short_check.py four_rows_short_certificate.json` | inequality (3.3): the matrices are positive definite, all signs, and all 116 coefficients agree; for equality, that the square of *D*(*x*) can be taken out | `that differ 0` and `PROVED` | 1 s |
| `python3 four_rows_check.py four_rows_certificate.json` | four rows, second program: all signs, and both sides of (3.2) on random graphs until these span the space in which both sides are linear | `identity: proved` | 2 minutes |
| `python3 symbolic5.py five_rows_certificate.json` | five rows: all signs, and all coefficients of (3.2) agree | `coefficients that differ 0` and `IDENTITY PROVED` | 20 s |
| `python3 five_rows_check.py five_rows_certificate.json` | five rows, second program: all signs, and both sides of (3.2) on 3 random graphs modulo 2<sup>31</sup> − 1 (a test only) | `equal` for every graph | 20 s |
| `python3 equality_check.py four_rows_certificate.json five_rows_certificate.json` | the two facts used in the first proof of the case of equality, for four and five rows | `outside clique unions: True` twice, each with a nonempty list of star terms | 3 s |
| `python3 equality5.py five_rows_certificate.json` | the same facts for five rows, second program | `same set True`, a nonempty list of star terms, `no exception` | 2 s |

`symbolic5.py` meets 1,506 classes of graphs. There are 1,518; at the other 12 neither side has a contribution.

## Who checked what

All agents are AI systems. No person has checked these files.

- The agent who found the certificates wrote `four_rows_check.py` and `five_rows_check.py`.
- A second agent wrote `symbolic_check.py`, `symbolic5.py` and `equality5.py` from the description of the terms and the two files, without the code of the first agent. It has also read the written proofs of the paper.
- Another agent found the short certificate and wrote `four_rows_short_check.py`. A further agent confirmed it with an exact program of its own, which is not included here.
- The agent who wrote the paper wrote `equality_check.py`.
- A further agent confirmed the signs and the identity for five rows with a program of its own, which is not included here.

## Tests of the written proofs

The programs in `tests` are not part of any proof. They run the steps of the written proofs on small random cases, or look for counterexamples to the open questions. No violation and no counterexample was found. Run them in the folder `tests`.

| Command | Part of the paper | Arithmetic | The output must contain | Time |
|---|---|---|---|---|
| `python3 theorem_2_1.py` | Theorem 2.1 and the capacity step in its proof | exact | `no violation` | 1 s |
| `python3 three_rows.py 1` | Section 3.1 | exact | `all assertions hold` | 40 s |
| `python3 search_stop.py 1` | Section 4, the search | exact | `no violation` | 50 s |
| `python3 search_stop_fixed_labels.py 1 30` | Section 4, the search as it is used in Section 5 | exact | `all assertions held` | 30 s |
| `python3 section_6.py` | Theorems 6.1 and 6.2(b) | exact | `no violation` | 65 s |
| `python3 constructive_proof.py 1 30` | Theorem 6.1, the [constructive proof](constructive-proof.md) for equal weights | exact | `all assertions held` | 30 s |
| `python3 theorem_6_3.py 30 1` | Theorem 6.3, two row sizes | exact | no error; largest f(Y) at most 0 | 30 s |
| `python3 theorem_6_3_direct.py` | Theorem 6.3, any row sizes | exact | `no violation` | 45 s |
| `python3 section_7.py` | Theorems 7.1 and 7.2 | floating point | `no violation` | 25 s |
| `python3 theorem_7_3.py` | Theorem 7.3 | exact | `no violation` | 15 s |
| `python3 question_8_4.py` | Question 8.4, random graphs | floating point | `failures 0` twice | 90 s |
| `python3 question_8_4_sat.py K 2 3 60 4,4,3/4,3,3` | Question 8.4, partial search | SAT solver | no `COUNTEREXAMPLE` | 3 s |
| `python3 question_8_5.py 40` | Question 8.5, random graphs | floating point | `no violation` | 40 s |
| `g++ -O2 -std=c++20 question_8_5_search.cpp -o search85`, then `./search85 1 20 3 3` | Question 8.5, search for bad graphs | floating point | `no violation` | 20 s |
| `python3 question_8_6.py 60 1` | Question 8.6 | exact | `violations 0` in every line | 60 s |
| `g++ -O2 -std=c++20 -march=native search.cpp -o search`, then `./search 4 4 4 0 7 20 1 0.3` | Conjecture 1.1, simulated annealing | exact counts | no `COUNTEREXAMPLE` | 20 s |

`section_7.py` and `question_8_4.py` need NumPy and SciPy, `question_8_5.py` NumPy, `question_8_4_sat.py` the SAT solver CaDiCaL (program `cadical`), and the two C++ programs a C++20 compiler. The number of graphs given in the paper for Question 8.6 comes from longer runs. The probabilities in Section 5 were not simulated.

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
