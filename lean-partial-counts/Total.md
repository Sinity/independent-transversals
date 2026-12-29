# Equality for the total weight of partial transversals

For at least three rows, the [equality theorem](Total/Main.lean) determines all minimizers in the activity interval of the original row bound. It uses the [same definitions](../lean-two-inequalities/Definitions.lean) as the comparison theorem.

A system has rows of mass 2, and the labels in conflict with one label have mass at most 1. At activity t a partial choice has the product of t·m over its labels as weight. Let ρ = (1 + √(1+4t))/2 and n ≥ 3.

| Lean | Statement |
|---|---|
| `total_ring_eq_iff` | If 0 < t and t/√(1+4t) ≤ log ρ, the total weight is ρ^(2n) + (ρ−1)^(2n) iff the system, without labels of mass 0, is one ring of all n rows (`IsRing` of the public `Definitions.lean`, for a bijection from Z/n to the rows) |
| `partial_transversals_eq_iff` | Graphs with rows of 2d vertices, at most d neighbours in the other rows. The partial independent transversals with weights (2/d)^size have total weight 4^n + 1 iff the cross-row edges form one ring |
| `below_of_le_three` | the condition on t holds for 0 < t ≤ 3. By the published `row_threshold` it holds exactly up to τ, 3.070868 < τ < 3.070873 |
| `row_bound` | `Ring.RowBound t`, the hypothesis of [the total comparison](Ring/Total.lean), from the published `Neutral.ringOcc_le` (`row_ring`) |
| `total_eq_iff` | `Ring.total_eq_iff` of [the total comparison](Ring/Total.lean) without that hypothesis |
| `total_eq`, `used_eq` | the published sums over choices are `Ring.Q` and `Ring.Q − Ring.vacant` |
| `ringLike_iff` | the two definitions of a ring agree, for at least two rows |

The proof first derives the row bound in the weighted model. Equality at one positive activity forces equality of every coefficient. The three-row coefficient imposes the local structure, and a disconnected union cannot attain the full ring value. See [the comparison](Ring/Total.lean), [connected components](Ring/Component.lean) and [the equality proof](Ring/TotalEquality.lean).

**Scope of this file.** The equality criterion above assumes at least three rows. One row always ties, and at two rows the paper gives equality for all saturated pairs. For hard conflicts [the extended total bound](README.md#total-weight-and-row-probabilities) reaches 6300/1369, including the [equality criterion](Weight/PairFinal.lean) for *n* ≥ 3 and 0 < *t* ≤ 6300/1369. The [comparison at a single row](WorstRow.md) holds universally only through τ. The explicit equality theorems take rows and label types in `Type`. The earlier bound `Weight.ringZ_le_Z` through 9/2 allows arbitrary universes.

## Reproduction

From the repository root run `lake env bash lean-partial-counts/total.sh` with the pinned Lean and mathlib. It rebuilds the dependencies in a temporary directory, prints the statements in [CheckTotal.lean](CheckTotal.lean) and checks 19 axiom reports.

From this directory run both independent checks.

* `python3 -IB tests/total_direct.py` compares 295 small systems at four activities using exact rational arithmetic.
* `python3 -IB tests/graphs_total.py` checks the graph equivalence on all 51 admissible graphs for n = 3 and all 513 for n = 4 at d = 1, plus 440 selected graphs at n = 3, d = 2.

## Components for fixed size

[Parts.lean](Ring/Parts.lean) gives the component descriptions in the same replay. For size three and n ≥ 3 the equality systems split into saturated pairs and rings of length at least three. For size four and n ≥ 5 only rings of length at least three are allowed. Run `python3 -IB tests/parts_direct.py` for direct graph checks at d = 1.

AI systems developed and checked these proofs under Sinity’s direction.
