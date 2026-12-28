# Sharpness of the five-conflict bound

For Section 3 of [*Pointwise bounds for random independent transversals*](../../paper/pointwise.pdf).

Run `bash lean-energy/OrderedLaws/check.sh` from the repository root with the pinned Lean and Mathlib 4.37.1 dependencies available. The script compiles in a fresh directory and checks the named declarations for unexpected axioms.

## SharpSix.lean

Labels are indexed from 0 to 3, with 3 the distinguished star label in
each row. Given the first row is uniform, a conditional kernel K gives
joint masses K(i,j)/4. Thus row sums one say the rows of K are probability
vectors, and column sums one give the second uniform marginal. A conflict
requires zero mass. The two caps on a vector p are max p ≤ 1/2 and
4 Σ p² ≤ 2.

* `SharpSix.shapes` checks both degree bounds, an empty last column and
  six or five incidences respectively. The forward degree bound gives
  the two-forbidden-label hypothesis for each first-row history.
* `SharpSix.obstruction` rules out any such real kernel on the off-diagonal
  conflicts in the first three labels, even allowing a different choice
  of cap at each history. Each of the first three histories requires at
  least half on the star. The star column would sum to at least 3/2.
* `SharpSix.feasible` verifies an explicit kernel satisfying both caps
  after just the conflict (0,1) is deleted.

These Lean results cover sharpness and a boundary example. The general
five-incidence theorem and the wire argument are by hand.
