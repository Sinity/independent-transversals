# Partial choices at positive activity: an exact threshold for one row

Sinity · 27 December 2026 · Supplement to [Two inequalities for counting independent transversals](../../paper/two-inequalities.pdf), version 2, and to [Clear rows](../../paper/clear-rows.pdf), Section 13

Take *n* rows of labels with the [weights and conflicts of the paper](../Definitions.lean). Each row has total mass 2, and the labels in conflict with one label have total mass at most 1. Choose labels in *some* of the rows, at most one in each, with no two in conflict. For *t* > 0 give a choice of labels *x*₁, …, *x*ₖ the weight *t*ᵏ·*m*(*x*₁)⋯*m*(*x*ₖ). Let *Q*(*t*) be the sum of all weights, and draw a choice with probability proportional to its weight. How likely is it that a prescribed row is used?

In the ring every row is used with a probability that tends to

$$
1-\frac1{\sqrt{1+4t}}
$$

as the ring gets longer. We ask when this limit is a lower bound for every row of every system.

**Theorem.** Let τ = 3.07087… be the positive solution of

$$
\frac{t}{\sqrt{1+4t}}=\log\frac{1+\sqrt{1+4t}}2 .
$$

1. For 0 < *t* ≤ τ every row of every finite system is used with probability **strictly above** 1 − 1/√(1+4*t*).
2. For every *t* > τ some finite system has a row that is used with probability strictly below this number.
3. For 0 < *t* ≤ τ and *n* ≥ 1 rows,

$$
Q(t)>\left(\frac{1+\sqrt{1+4t}}2\right)^{2n}.
$$

The right side in part 3 is the ring's value up to a factor 1 + *o*(1), as *n* grows.

**Graphs.** Let the vertices of a graph be divided into *n* ≥ 1 rows of 2*d*, with at most *d* neighbours of each vertex in the other rows. Give a partial independent transversal with *k* vertices the weight (2/*d*)ᵏ. The total weight is more than 4ⁿ. This is part 3 at *t* = 2.

**Labels that meet few rows.** Suppose every label has neighbours in at most *q* other rows. Put *r* = (√(1+4*t*) − 1)/2 and *x* = *r*/(1+2*r*). Then the bound 1 − 1/√(1+4*t*) holds for every row of all these systems **if and only if**

$$
\left(\frac{1+rx/q}{1-x/q}\right)^q\le 1+r .
$$

For *q* = 1 this is true at every activity. For *q* = 2 it says *t* ≤ 2 + √5.

## What this does not say

These are choices on some of the rows, at a positive activity. The conjecture of Buys, Kang and Ozeki concerns choices on all rows, that is the leading coefficient of *Q*. Nothing here decides it. Part 2 is about one row. It does not show that the bound in part 3 fails above τ.

## Lean

All statements above are proved in Lean, with no additional hypotheses. [`CheckActivity.lean`](../CheckActivity.lean) states them with Mathlib and the three definitions `IsSystem`, `IsChoice` and `weight` only.

| Statement | Lean name |
|---|---|
| Parts 1 and 2, with 3.070868 < τ < 3.070873 | `row_threshold` |
| Part 1, strict, with the equation for τ | `row_strict` |
| Part 3 | `total_weight` |
| Graphs | `partial_transversals` |
| At most *q* rows, exact range of *t* | `row_threshold_of_cap` |
| *q* = 2 and *q* = 1 | `row_threshold_two`, `row_of_one` |

The case of a cap is proved with ≤. For *q* = 1 and *q* = 2 this gives no information on equality.

## Idea of the proof

Let *a* = 1/(1+*r*). The proof shows more: any set of labels of mass at most 1 is avoided with probability at least *a*, even if some rows have mass less than 2 and the missing mass is replaced, at the rate *a*, by weight for leaving the row empty.

Delete the conflicts of the marked labels. This keeps the weight of the choices avoiding them and increases the total. Now scale the marked masses by *s*. The total weight is a polynomial in *s*. At *s* = *a* the marks act exactly like missing mass, so by induction every deletion of a further row changes the weight by a bounded factor. This controls all coefficients of the expansion at *s* = *a*. Its constant and linear terms cancel against each other in the worst case, and the sums of the later terms have a sign exactly when *t* ≤ τ.

For part 2, a label of the root row meets *q* rows in blocks of mass 1/*q*, and the other labels of these rows start long paths. As the paths get longer and then *q* grows, the conditions above become sharp. These trees are variants of those in [Clear rows](../../paper/clear-rows.pdf), Theorem 12.3.

Part 3 follows by integration, because *t*·*Q*′/*Q* is the mean number of used rows.

| File | Content |
|---|---|
| [`Signs`](Signs.lean), [`Sign`](Sign.lean), [`Scalar`](Scalar.lean), [`Digits`](Digits.lean) | signs of the partial sums, the equation for τ and its digits |
| [`Coeff`](Coeff.lean), [`Abel`](Abel.lean), [`Polynomial`](Polynomial.lean), [`Newton`](Newton.lean) | coefficients of the expansion, also with a cap |
| [`Expansion`](Expansion.lean), [`Avoid`](Avoid.lean) | removing the conflicts of the marks, and the induction |
| [`Main`](Main.lean), [`Cap`](Cap.lean) | rows, total weight and graphs, without and with a cap |
| [`Gadget`](Gadget.lean), [`Sharp`](Sharp.lean), [`CapSharp`](CapSharp.lean) | the finite trees above the threshold |

## Checking it

From the parent Lake project, with Lean and Mathlib 4.37.1:

```sh
lake exe cache get
lake build CheckActivity
```

This prints the axioms of the seven statements: `propext`, `Classical.choice` and `Quot.sound`. [`partial_choices.py`](../../computations/two-inequalities/partial_choices.py) tests the inequalities with exact fractions on small systems, independently of the Lean files. It also evaluates a tree at *t* = 3.1 whose root is used with probability 0.7268193…, below the limit 0.7268208….

AI systems developed and checked the argument, the formalization and the exposition under Sinity's direction. No independent human review is claimed. We know of no earlier statement of this threshold, but have not made an exhaustive search.
