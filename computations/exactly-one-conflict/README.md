# Trees with too many single conflicts

Two trees of rows from the end of Section 8 of [*Rows without conflicts*](../../paper/rows-without-conflicts.pdf). In both, every load is at most 1/2.

- `tree_1002.json`, 1002 rows: exactly one conflict is 501578.47… times as likely as no conflict. The inequality (D) needs a quotient of at most 501501, so it is false for this tree.
- `tree_360.json`, 360 rows: exactly one conflict, at row 0, is 359.58… times as likely as no conflict. For the ring the quotient is at most 359.

`python3 check.py` verifies the conditions and computes the quotients in exact fractions, in less than a second. It needs only the Python standard library.

For larger trees, with 36,183 rows and more, Lean proves that (D) is false: `exists_trees`, `not_ineqD` and `no_polynomial` in [`lean-free-rows`](../../lean-free-rows/).
