# Tests for Section 13 of "Clear rows"

Python 3, standard library only.

- `check_k_rows.py` (no arguments, about one minute) checks the two inequalities for graphs in the proof of Theorem 13.1 on all graphs with four and five vertices. The proof uses this check. The rest of the program tests the other steps of Section 13 on random systems.
- `check_theorem_13_2.py SEED SECONDS` tests the steps of the proof of Theorem 13.2 on random systems with all z_i >= 1.65, for example `python3 check_theorem_13_2.py 1 60`.

Random tests are no proof.
