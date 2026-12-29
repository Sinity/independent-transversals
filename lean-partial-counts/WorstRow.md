# The worst row and the finite ring

These proofs cover Theorems 1.5 and 1.6 of Sinity, [*The ring minimizes weighted sums*](../paper/ring-sums.tex), §§1, 8 and 9. They also apply to Theorems 3 and 5 of [*Partial independent transversals and the ring*](../paper/partial-transversals.tex), §§3 and 8.

The [system](../lean-two-inequalities/Definitions.lean) is finite. Each row has mass 2 and the neighbors of each label in other rows have mass at most 1. We consider hard conflicts only. At activity *t* > 0 an empty row has weight 1/*t*, and an occupied row contributes the mass of its chosen label. Equivalently, multiply all factors by *t*. The row and label types in the main statements are in Lean's `Type`.

## Statements

| Declaration | Scope |
|---|---|
| [`Worst.positiveValues_eq`](Worst/Support.lean) | The set of use probabilities for strictly positive masses with empty weight 1/*t* equals the set with nonnegative masses in activity notation. The proof erases labels of zero mass and rescales every choice. |
| [`Worst.crossing_exists`, `Worst.frac_spec`, `Worst.endpoint`](Worst/Endpoint.lean) | Unique positive crossing 3.070868 < τ < 3.07087, the condition `Neutral.Below t` iff *t* ≤ τ for *t* > 0, the unique parameter *r* ∈ (0,1) with *t* = *r*/(1−*r*)², and agreement of the two choices of *b* at τ. |
| [`Worst.worst_row_all`](Worst/Theorem.lean) | Over all finite systems and designated rows, the infimum is 2*b*/(1/*t*+2*b*). For *t* ≤ τ use *b* = 1−*r*, giving 1−1/√(1+4*t*). For *t* ≥ τ use the largest solution in (0,1) of *b* = exp(−1/(1/*t*+2*b*)). No finite system attains the infimum. |
| [`Worst.one_jump`](Worst/Theorem.lean) | For positive activities the only discontinuity is *t*₀ = *X*²/(*X*−1) ∈ (4.5373,4.5374), where exp(*X*) = 2*X*² and 1 < *X* < 2. At *t*₀ the value and left limit equal 1/*X* > 0.67. The right limit exists and is at most 0.19. Every larger activity has value strictly below 0.19. |
| [`Worst.every_row`, `Worst.every_row_iff`](Total/EveryRow.lean) | Every row has occupancy at least 1−(1−*r*²ⁿ)/((1+*r*²ⁿ)√(1+4*t*)) for 0 < *t* ≤ τ. At each higher activity some positive-mass system violates this bound. For *n* ≥ 3 equality at any specified row in the valid range characterizes one ring of all the rows. |
| [`Total.Row.row_ring_eq_iff`, `Total.Row.row_ring_lt`, `Total.Row.partial_transversals_row_eq_iff`](Total/Row.lean) | The equality and strictness statements in activity notation. For graphs with 2*d* vertices per row and cross-row degree at most *d* > 0, at *t* = 2 the weight is (2/*d*) to the size of the choice. The ring probability is 1−(4ⁿ−1)/(3(4ⁿ+1)). |

The ring criterion requires a bijective cyclic order. For this order `IsRing` specifies halves of mass 1. The cross-row adjacency test ignores zero-mass labels. The finite comparison includes one and two rows. `Worst.single_row` gives equality for one row, and `Worst.ring_attains` includes the two-row ring. The classification requires at least three rows.

## Proof

* [Avoidance](Worst/Avoid.lean) and [sharpness](Worst/Sharp.lean) use the [positive-activity machinery](../lean-two-inequalities/Activity/Activity.md). Above the crossing the strict lower bound follows from the sign of partial sums of the expansion at the fixed point. To prove sharpness, first take branching to infinity at fixed depth, then depth to infinity. Below the crossing the path recursion suffices.
* The [jump bounds](Worst/Jump.lean) and [continuity proof](Worst/Continuity.lean) use the smallest positive solution of 1/*x*−2 exp(−*x*) = 1/*t*. It is increasing and left continuous. A gap on its right forces a local minimum of this curve.
* For equality in the [finite comparison](../lean-two-inequalities/Activity/RingCompare.lean), [deletion](Total/Step.lean) forces full load and tight neighborhoods. [Strict polynomial bounds](Total/Strict.lean) exclude [marks spread across rows](Total/Spread.lean) in the full systems needed here. [Tracing](Total/Trace.lean) the tight sets gives [connectivity and concentration of each load in one row](Total/Path.lean). [The ring criterion](Total/Main.lean) finishes the proof. The full auxiliary Lemma 9.1 for deficient rows is outside this verification.

These are row statements. They make no assertion about the range of the total-weight or stability theorems.

## Replay

From the repository root with its pinned Lean 4.37.1 and Mathlib dependencies prepared, run

```sh
lake env bash lean-partial-counts/check-ring-sums.sh
python3 -I lean-partial-counts/tests/graphs_row.py
python3 -I lean-partial-counts/tests/worst.py
```

The joint script for row and total bounds compiles into a fresh directory, prints the [statements](CheckRingSums.lean) and checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The two Python tests are separate from the proofs. They use exact arithmetic on small graphs and floating-point examples, respectively. The tree recursion checks approximation to within 10⁻⁴ at four activities. Only Lean certifies the threshold and jump bounds here.

Sinity directed the research. AI systems developed the mathematical arguments, Lean formalizations, tests and exposition. The code uses the repository's Apache-2.0 license.
