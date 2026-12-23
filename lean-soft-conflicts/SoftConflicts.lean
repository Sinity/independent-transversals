module

public import SoftConflicts.Graph

@[expose] public section

/-!
# The ring bound for soft conflicts

Every conflict has the weight `1 - u`, with `0 ≤ u ≤ 1 / 220`. Among all graphs on `n ≥ 3` rows of
`2 * d` labels with at most `d` neighbours at every label, the ring has the least total weight.

* `Statement`: definitions and statement for graphs.
* `Numbers`: the numbers for a single row, a path and a ring.
* `Mean`: the mean weight changes little when a row is removed.
* `Second`: the second-order polynomial, the defects, and the derivative along a segment.
* `Third`: the error of third order is at most `2.6 * u ^ 3` times the distance of two systems.
* `Link`, `Round`: every system is close to a system of links between halves of rows.
* `Pieces`, `Lower`: the bound for links between halves, one path or ring after the other.
* `Main`: the bound with its gain and the case of equality, for conflicts with values in `[0, 1]`.
* `Graph`: the bound for graphs.
-/
