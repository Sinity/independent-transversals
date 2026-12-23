# Tests for Section 13 of "Clear rows"

Python 3, standard library only.

- `check_k_rows.py` (no arguments, about one minute) checks the two inequalities for graphs in the proof of Theorem 13.1 on all graphs with four and five vertices. The proof uses this check. The rest of the program tests the other steps of Section 13 on random systems.
- `check_theorem_13_2.py SEED SECONDS` tests the steps of the proof of Theorem 13.2 on random systems with all z_i >= 1.65, for example `python3 check_theorem_13_2.py 1 60`.
- `lemma_13_7.py SYSTEMS SEED KMAX` computes the error term eta of Lemma 13.7 for unions of many copies of small random systems, with 60 digits. `python3 lemma_13_7.py 400 5 200` (a few seconds) finds values up to 1.97 epsilon^2; the lemma gives 13 epsilon^2.

Random tests are no proof.
