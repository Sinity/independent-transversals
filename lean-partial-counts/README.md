# Fixed-size partial transversals

These files belong to [*The ring minimizes weighted sums*](../paper/ring-sums.pdf): Theorem 1.7 for *k* = 3 and *k* = 4, and the case of equality in Theorem 1.2 B. The text below uses the numbers of the [earlier paper](../paper/partial-counts.pdf).

[How many choices fill exactly k rows?](https://sinity.github.io/math/papers/partial-counts.pdf), Section 1, Theorem 1 (inequality only, in the cases below).

In `ExactRows.System`, labels form any finite type with decidable equality. A row map has codomain `Fin n`. The mass of each row is two. Zero weights are allowed. Conflicts are symmetric and cross rows. A legal set has distinct rows and no conflict. `T k` sums products over legal sets of cardinality k. For equal weights 1/d this is the usual count divided by d^k. The comparison `ringValue n k` is the paper's explicit 2n binom(2n−k,k)/(2n−k).

* `three` gives the bound at k = 3 for all n ≥ 3 and load at most one. `three_average` needs only directed conflict mass E ≤ 2n. Even without that assumption, `three_deficit` gives a correction (2n−4)(n−E/2) to the ring value. For n = 3 this means T₃ ≥ 8−E. Empty conflicts give equality at 8.
* `sparse` gives the bound at every 0 ≤ k ≤ n with n positive if the maximum load is bounded by d ≤ 1 and (2n−k)d ≤ 2(n−k+1). Here d denotes a mass bound. For k = n this requires d ≤ 2/n. The larger module below extends these results at k = 3 and k = 4.

Marking one element (`mark`) counts each legal (j+1)-set j+1 times. A legal j-set leaves mass at least 2(n−j)−jd available. The cap in `sparse` makes this at least (j+1)R(n,j+1)/R(n,j) for every j < k. At j = 2 a sharper sum is possible. Count blocked extensions by their directed conflict and the remaining chosen label. The latter must avoid both endpoint rows, so it has mass at most 2n−4. This yields 3T₃ ≥ (2n−4)(T₂−E). Combining with 2T₂ ≥ 2n(2n−2)−E gives the deficit formula.

Run `lake env bash /absolute/path/to/check.sh` from a prepared Lean 4.37.1 project with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The script compiles a clean copy, imports the result and checks the named axiom dependencies.

## Reproduce the check

Run these commands here with Elan and Git installed.

```sh
lake update
lake exe cache get
lake env bash check.sh
```

AI agents developed and checked this supplement under Sinity’s direction. No independent human review is claimed.

## The ring attains the reference values

[CheckRing.lean](CheckRing.lean) lists the statements. With the same pinned dependencies run `lake env bash ring.sh` here. This checks 26 declarations after compiling the unchanged ExactRows and the ring modules from source. Only propext, Classical.choice and Quot.sound are permitted.

In [Ring/Main.lean](Ring/Main.lean), `IsRing` splits each row into two halves of mass one. The upper half conflicts exactly with the lower half of the next row, cyclically. Legal sets choose distinct nonadjacent positions on the cycle of length 2n. Summing out the labels gives `T_eq` for all 0 ≤ k ≤ n. The count also works for two rows with two complete conflict blocks.

[Ring/Sharp.lean](Ring/Sharp.lean) gives `three_least` for n ≥ 3 and `count` for the concrete system with d ≥ 1 vertices per half. It has dᵏR(n,k) choices and 2dⁿ full choices. The equality criteria below use conditions on individual rows.

For [Partial independent transversals and the ring](https://sinity.github.io/math/papers/partial-transversals.pdf), Section 2, `Q_sqrt` and `vacant_div` give the total weight and the probability that a specified row is empty at each activity t ≥ 0. Put ρ = (1 + √(1 + 4t))/2. The total is ρ²ⁿ + (ρ−1)²ⁿ. The weight with a row empty is their difference divided by 2ρ−1. These are formal values for the split ring in ExactRows. The correspondence to the earlier comparison proofs in a different model is by reading. This supplement does not cover the paper's separate one-row convention or arbitrary two-row systems of load one.

## Three and four selected rows

The number n denotes the total number of rows. These additional statements use the same ExactRows system. Zero masses are permitted. The bound on load is one.

* For k = 3 and n ≥ 3, [T_three and excess](Ring/Three.lean) give the exact count and the difference from the ring in terms of directed conflict, wedge and triangle sums. [three_eq_iff](Ring/Three.lean) characterizes equality by requiring every positive label to have unit load and all its positive neighbours to lie in one row. Equivalently, every row belongs to a saturated pair or has complete conflict blocks of mass one with two distinct rows.
* For k = 4 and n ≥ 5, [four_gain](Ring/FourRows.lean) bounds the difference from the ring. [four_eq_iff_split](Ring/FourEquality.lean) requires the second alternative at every row. The theorem does not assert this for n = 4.
* [Graph](Ring/Graph.lean) gives the bounds and equality tests on simple graphs with 2d vertices per row and at most d neighbours in other rows, for positive d. Edges inside a row are immaterial.
* [Parts](Ring/Parts.lean) converts the local equality criteria into a partition of the rows. For k = 3 and n ≥ 3 the parts are saturated pairs or split rings of at least three rows. For k = 4 and n ≥ 5 every part is a split ring of at least three rows. Positive labels in distinct parts have no conflicts across parts. The file is checked by `total.sh` below. Run `python3 -IB tests/parts_direct.py` for direct counts on small systems.
* The full range of the paper, its general stability estimates and the unit-load comparison for k ≥ 5 remain outside this supplement.

## Total weight

For at least three rows and positive activity up to the single-row threshold, [Total](Total.md) proves that the ring is the only minimizer after ignoring labels of zero mass and relabelling. The proof includes the graph case at activity two.
