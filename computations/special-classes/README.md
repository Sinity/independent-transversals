# Programs for "Counting independent transversals at twice the maximum degree"

Most of these programs test the statements and the main steps of the proofs on random systems, and no proof uses them. The exceptions are `forest_certificate.py`, which is part of the proof of Theorem B.4, and `fourteen_rows.py`, which computes the number *Z* in Theorem 10.2. They need only Python 3. `t2.py` takes a seed as its argument; start `t5m.py` in this folder, because it reads `t5.py`.

The programs were written for the paper *When are there at least 2dⁿ independent transversals?* Numbers in their comments and output are those of that paper; this table has the new ones.

| Program | Section now | In the output |
|---|---|---|
| `t7.py` | 8.2, 8.3 | 3 |
| `layers.py` | 8.1, on grids and random systems, in floating point; it runs for 50 seconds, so the number of systems depends on the machine | 3, Theorem A |
| `t5.py`, `t5m.py` | 7.1 | 4 |
| `t4.py` | 7.3 | 5 |
| `t2.py`, `t2b.py` | 4 | 6 |
| `t3.py` | 5.1 | 7 |
| `t6.py` | 5.2 | 8 |
| `check_one_row.py` | 9.3, and the weighted bound for forests; run with `3000 1` for the paper | 10 |
| `no_good_row.py` | 10.1, flat weights without a good row, enclosed exactly | A.1 |
| `fourteen_rows.py` | 10.2, the system with 14 rows: loads, value of the game, *Z* | A.2 |
| `three_proofs.py` | B.2 (floating point) and B.3 (exact), random systems | A.4, A.5 |
| `forest_certificate.py` | B.4, the four polynomials of the proof | B |
| `bound_one_half.py` | B.4, paths for which the inequality fails if labels may have load above 1/2 | B |
| `t9.py` | Section 7 of *A weighted counting conjecture for independent transversals*, exact count for the example with one and two blocks, d = 2 | 9 |

`second-reader/` has the programs of the second reader: `tests.py` (Lemma 2.3, Sections 7 and 8), `tests2.py` (Sections 4 and 5), `bip.py` (Section 5.2), `caps.py` (the table in Section 8.2) and `perf.py` (Proposition 7.3 of the weighted paper).
