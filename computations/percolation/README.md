# Checks for *When does an independent transversal survive?*

Run `python3 -I check.py` with assertions enabled. Only the standard library is needed.

* The forest check enumerates retained subsets and supports of lists sampled with replacement on a three-row path.
* For 2 to 8 split pairs and 1 to 10 draws, the program counts outcomes by composing binary relations around the cycle. This permits every legal local choice, including use of both directions at once. It checks the resulting exact rational probabilities against the formula in Theorem C.
* The blocker check builds the degree-two graphs, enumerates all missing sets of at most four vertices, and checks for surviving transversals by backtracking. It covers the ring on 2 to 7 rows, its single mixed split on 3 to 8 rows, and the double split on 4 rows.

These are finite examples. See the [paper](../../paper/percolation.pdf) for general proofs and the [formalization guide](../../lean-percolation/README.md) for the Lean scope.
