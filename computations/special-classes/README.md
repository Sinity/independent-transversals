# Tests for "When are there at least 2d^n independent transversals?"

Most of these programs test the statements and the main steps of the proofs on random systems, and no proof uses them. The exceptions are `forest_certificate.py`, which is part of the proof of Theorem B.1, and `fourteen_rows.py`, which computes the number *Z* in Theorem A.2. They need only Python 3. `t2.py` takes a seed as its argument; start `t5m.py` in this folder, because it reads `t5.py`.

| Program | Section |
|---|---|
| `t7.py` | 3 |
| `layers.py` | 3, Theorem A: the inequalities on grids and random systems, in floating point; it runs for 50 seconds, so the number of systems depends on the machine |
| `t5.py`, `t5m.py` | 4 |
| `t4.py` | 5 |
| `t2.py`, `t2b.py` | 6 |
| `t3.py` | 7 |
| `t6.py` | 8 |
| `t9.py` | 9, exact count for the example with one and two blocks, d = 2 |
| `check_one_row.py` | 10, the bounds of Section 10.1 and the weighted bound for forests; run with `3000 1` for the paper |
| `no_good_row.py` | A.1, flat weights without a good row, enclosed exactly |
| `fourteen_rows.py` | A.2, the system with 14 rows: loads, value of the game, *Z* |
| `three_proofs.py` | A.4 (floating point) and A.5 (exact), random systems |
| `forest_certificate.py` | B, the four polynomials of the proof |
| `bound_one_half.py` | B, paths for which the inequality fails if labels may have load above 1/2 |

`second-reader/` has the programs of the second reader: `tests.py` (Sections 2 to 5), `tests2.py`, `bip.py` (Section 8), `caps.py` (the table in Section 3) and `perf.py` (Proposition 9.3).
