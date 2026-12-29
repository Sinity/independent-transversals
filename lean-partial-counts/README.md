# Partial transversals and the ring

These files accompany Sinity, [*The ring minimizes weighted sums*](../paper/ring-sums.pdf), version 3.

## Total weight and row probabilities

Theorems 1.2 B, 1.5 and 1.6 concern hard conflicts. In the [finite system](../lean-two-inequalities/Definitions.lean) label masses are nonnegative and sum to 2 in each row. At every label, even one of mass zero, the total mass of neighbours outside its row is at most 1. A partial choice takes at most one label per row and avoids conflicts. With activity *t*, its weight is the product of *t* times the mass over the chosen labels. In a graph with 2*d* vertices per row and cross-degree at most *d*, use mass 1/*d*, where *d* is a positive integer.

* [Total weight](Weight/PairFinal.lean). Write ρ = (1 + √(1 + 4*t*))/2. For *n* ≥ 1 and **0 ≤ *t* ≤ 6300/1369**, `Weight.total_pair_le` bounds the sum below by ρ²ⁿ + (ρ−1)²ⁿ. Every system ties at zero activity. For *n* ≥ 3 and positive *t* in this range, `Weight.total_pair_eq_iff` characterizes equality by one ring through all the rows on positive support. The two halves of each row have mass one. The [earlier proof](Total.md) supplies the equality test at low activity.
* [Graph polynomial](Weight/Endpoint.lean). In `Weight.graph_pair_le` each independent choice of size *k* has weight (*t*/*d*)ᵏ. With *N*ₖ = `Weight.graphCount G k`, [`Weight.graph_series`](Weight/FinalCorollaries.lean) groups the choices by size. On the same closed interval `Weight.graph_pair_by_size` compares the **sum** of *N*ₖ(*t*/*d*)ᵏ for 0 ≤ *k* ≤ *n* to the ring value. This includes *N*₀ = 1 and gives no coefficientwise conclusion.
* [Empty weights](Weight/Endpoint.lean). At positive *t*, [dividing by *t*ⁿ](Weight/Empty.lean) gives each empty row weight *z* = 1/*t*. The bound and equality test for *Q*(1/*t*) are [`Weight.hard_pair_le` and `Weight.hard_pair_eq_iff`](Weight/PairFinal.lean). For **z ≥ 1369/6300**, `Weight.vacancy_root` identifies the root ℓ ≥ 1 of ℓ + 1/ℓ = *z* + 2 and `Weight.vacancy_pair` gives *Q*(*z*) ≥ ℓⁿ + ℓ⁻ⁿ. In `Weight.graph_vacancy_pair` the graph sum with factor *dz* per empty row is at least *d*ⁿ(ℓⁿ + ℓ⁻ⁿ). The conjecture for *z* = 0 remains open.
* The direct vacancy bound and both graph sums include the same equality criterion for *n* ≥ 3 at positive activity. Each graph half has *d* vertices. One row always ties. At two rows the written criterion at positive activity is saturation of every positive label.
* [Stability](Weight/Final.lean). Let *G* be the log ratio of the total to the ring value. [`spareMass` and `splitMass`](Weight/Loss.lean) give the unused load *D* and the split mass *S* with **ordered** pairs of distinct rows. For *n* ≥ 3 and 2 ≤ *t* ≤ 9/2, [`Weight.hard_stability`](Weight/Empty.lean) gives *G* ≥ (2*D* + *S*)/1000. The longer intervals below use different coefficients.
* [The worst row and the finite ring](WorstRow.md). The infimum over systems and designated rows is known for every positive activity. The comparison with a ring of the same size holds universally exactly through the threshold τ. For *n* ≥ 3, equality at one specified row in this range characterizes the ring.

### Stability for hard conflicts

For *n* ≥ 3 set *t* = *r*/(1−*r*)² and *T* = 2*D* + *S*. The [gain at activity two](Weight/SharpGain.lean) in `Weight.ratio_sharp_gain_strong` is at least (14497/150000)*D* + (38728591/3225600000)*S*. From *r* = 1/2 to 0.627973 we have two bounds for the loss on every initial subinterval. Both use monotonicity up to 0.569.

* [`Weight.pre_loss`](Weight/FinalPre.lean) uses [fifteen rational intervals](Weight/FinalCells.lean) to bound the loss by 0.00935844343*T*. This gives the first two lines below.
* [`Weight.pair_loss`](Weight/PairPre.lean) uses [thirty rational intervals](Weight/PairValues.lean) and a [joint bound](Weight/PairClose.lean) for the quadratic and covariance terms. The loss is at most (5897398153/10¹²)*T*. Rounding up gives [`Weight.pair_input`](Weight/PairFinal.lean), which supplies the 0.00596*T* hypothesis of [`Weight.final_46`](Weight/Final.lean). The last line below uses the smaller loss directly.

On the interval [0.627973, 0.63], the [product bounds](Weight/FreeProduct.lean) and [scalar estimates](Weight/FreeScalar.lean) control the probability of avoiding a set of marks. [`Weight.final_err`](Weight/FinalSum.lean) bounds the weighted sum of normalized errors by 1.814*T*, simultaneously controlling all the required subproblems. [`Weight.deriv_final`](Weight/FinalRatio.lean) gives *G*′(*r*) ≥ −2.89*T*, equation (27). Subtracting the appropriate earlier loss and the loss on this last interval from the gain yields the following exponential bounds on the total. The [transfer](Weight/FinalTransfer.lean) also takes equality back to activity two. Zero defect alone allows several components.

| Lean declaration | Activity | Exponent in the lower bound (ring value times exp) |
|---|---|---|
| `Weight.final_4562` | 2 ≤ *t* ≤ 4.562 | (11012339971/150000000000)*D* + (19711349503/50400000000000)*S* |
| `Weight.final_456632` | 2 ≤ *t* ≤ 4.56632 | (10895294971/150000000000)*D* + (47789503/50400000000000)*S* |
| [`Weight.final_63`](Weight/PairFinal.lean) | 2 ≤ *t* ≤ 6300/1369 | (109703715541/1500000000000)*D* + (63303277319/252000000000000)*S* |

Section 7.2 gives 0.005907*T* up to 0.627973 in an independent written argument. The full bounds of Theorems 1.1 and 1.3, including the seven stability lines for *n* ≥ 2 from activity two, and the extension to general costs in §7.3 have written proofs.

### Reproducing the checks

From the repository root with the pinned Lean 4.37.1 toolchain, Mathlib and Bash, run

```sh
lake exe cache get
lake env bash lean-partial-counts/check-ring-sums.sh
python3 -IB computations/ring-sums/activity.py
```

With the dependencies already built, omit the first line. The [script](check-ring-sums.sh) builds 117 project modules in a fresh directory, imports them together in [CheckRingSums](CheckRingSums.lean), prints the definitions and statements, and checks 232 distinct axiom reports. It requires no axioms for `Weight.FreeScalar.Box.late1` and exactly three for each other report, namely `propext`, `Classical.choice` and `Quot.sound`. The [Python arithmetic](../computations/ring-sums/) belongs to the written proof. AI systems developed and checked the arguments and code under Sinity’s direction.

## Fixed-size partial transversals

Theorem 1.7 is checked for *k* = 3 with *n* ≥ 3 and *k* = 4 with *n* ≥ 5. The discussion below uses the [earlier paper](../paper/partial-counts.pdf).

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

For [Partial independent transversals and the ring](https://sinity.github.io/math/papers/partial-transversals.pdf), Section 2, `Q_sqrt` and `vacant_div` give the total weight and the probability that a specified row is empty at each activity t ≥ 0. Put ρ = (1 + √(1 + 4t))/2. The total is ρ²ⁿ + (ρ−1)²ⁿ. The weight with a row empty is their difference divided by 2ρ−1. These are formal values for the split ring in ExactRows. The [comparison of models](Total/Choices.lean) identifies the sums. The ring formulas here use split rings with *n* ≥ 2. All saturated pairs tie for the total at two rows by §2 of the paper. No Lean classification at two rows is claimed.

## Three and four selected rows

The number n denotes the total number of rows. These additional statements use the same ExactRows system. Zero masses are permitted. The bound on load is one.

* For k = 3 and n ≥ 3, [T_three and excess](Ring/Three.lean) give the exact count and the difference from the ring in terms of directed conflict, wedge and triangle sums. [three_eq_iff](Ring/Three.lean) characterizes equality by requiring every positive label to have unit load and all its positive neighbours to lie in one row. Equivalently, every row belongs to a saturated pair or has complete conflict blocks of mass one with two distinct rows.
* For k = 4 and n ≥ 5, [four_gain](Ring/FourRows.lean) bounds the difference from the ring. [four_eq_iff_split](Ring/FourEquality.lean) requires the second alternative at every row. The theorem does not assert this for n = 4.
* [Graph](Ring/Graph.lean) gives the bounds and equality tests on simple graphs with 2d vertices per row and at most d neighbours in other rows, for positive d. Edges inside a row are immaterial.
* [Parts](Ring/Parts.lean) converts the local equality criteria into a partition of the rows. For k = 3 and n ≥ 3 the parts are saturated pairs or split rings of at least three rows. For k = 4 and n ≥ 5 every part is a split ring of at least three rows. Positive labels in distinct parts have no conflicts across parts. The file is checked by [total.sh](total.sh). Run `python3 -IB tests/parts_direct.py` for direct counts on small systems.
* The remaining sizes and stability estimates in Theorems 1.7 and 1.8 are outside this check.

## Total weight

The proof above uses an earlier result. For at least three rows and positive activity up to the single-row threshold, [Total](Total.md) proves that the ring is the only minimizer after ignoring labels of zero mass and relabelling. The proof includes the graph case at activity two.
