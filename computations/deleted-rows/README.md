# An inequality for deleting one row · programs

Python 3.10 or later, standard library only. Keep assertions enabled.
The two proof programs use integers and exact fractions.

- `python3 -IB corners.py` checks the single paths in Section 6.2. For lengths
  one and two the cycle starts at seven and six rows respectively. For
  lengths three and four it starts at four. The program checks each
  polynomial at degree plus one consecutive integers, then takes forward
  differences. Section 6.2 explains why the sign checks suffice.
- `python3 -IB one_cycle.py` checks Section 6.4 and retains ties for
  Theorem 6.4. The rows off the cycle number 3 to 127, with at most seven
  leaves and at least eight rows in total. The cutoff at 64 covers the
  infinite interval by (6.6). Of 1,721 parameter triples, Steps 1 and 2
  finish 1,702 and 11. The last eight give one limiting case and 25
  forest and length combinations to place. The program checks both
  final ties, resolved using positive links in the text.
- `python3 -IB tests.py` tests the lemmas of Sections 2, 5, 6, 7 and 8 on
  random systems. No proof uses these tests. `python3 -IB tests.py trees`
  runs one group.

The certificates for six, seven and eight rows are checked in
[`computations/deletions`](../deletions), and three rows with free labels
in [`computations/two-inequalities`](../two-inequalities).
