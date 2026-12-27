# Checks for *More independent transversals*

Python 3, standard library only. Paper: [`paper/more-transversals.pdf`](../../paper/more-transversals.pdf).

- `constants.py` (about 20 seconds) proves every numerical claim of the paper with rational numbers: the table in Section 1 and the comparison for 3 ≤ *d* ≤ 5708, the 221 inequalities for the stages in Section 5, and log *C* < log 7.629 in Section 6. Logarithms are enclosed between rational numbers. Floating point is used only for printing.
- `small_cases.py` (about 10 seconds) proves the two identities at the end of Section 3 by exact evaluation. It also tests the local inequality on random graphs with up to six rows and Lemma 5 on random systems of three sets. The tests are evidence, not proofs.
