# Four rows: a bound that grows with the number of missing edges

Lean 4 proof of the bound (6.1′) in the paper *Counting independent transversals: maximum degree two, or at most eight rows* ([PDF](../paper/degree-two-or-seven-rows.pdf)), and of the identity (9.4) and the case *χ* ≥ 0 of Lemma 9.5 (Lemma 9.3 in version 13) in *Counting independent transversals at twice the maximum degree* ([PDF](../paper/independent-transversals.pdf)). This is a Lake project of its own. It uses Lean and Mathlib 4.37.1.

There are rows of labels with weights. A full row has weight 2, and the labels in conflict with any one label have total weight at most 1. *Z* is the total weight of the choices of one label from every row without a conflict, and *e* the total weight of the conflicts.

| Lean name | Statement |
|---|---|
| `four_row_count` | Four rows of 2*d* labels, every label adjacent to at most *d* labels of other rows, *E* edges between different rows: *d*² *Z* ≥ (10 *d*² − 2*E*) *d*⁴, where *Z* is the number of independent transversals. |
| `four_row_bound` | The same with weights: *Z* ≥ 2 + 2(4 − *e*) for four full rows. |
| `three_row_identity` | Three rows of weights 2 − *a*ᵢ, with *A* = ∑ *a*ᵢ: *Z* = (2 − *A*)(4 − *A* − *e*) + ∑ *a*ᵢ*c*ᵢ − *a*₀*a*₁*a*₂ + *X*. Here *c*ᵢ is the weight of row *i* minus that of its conflicts, and *X* ≥ 0 is the sum over all choices of the weight times the number of conflicts beyond the first. |
| `three_row_bound`, `three_row_u_plus`, `three_row_u` | Lower bounds for three rows that follow from it if *e* ≤ 3 − *A*. |
| `full_row_step` | The step from *n* rows, some of them not full, to *n* + 1 full rows. |
| `surplus_condition` | *e* ≤ *n* − *A* is the same as ∑ *c*ᵢ ≥ *A*. |

[`ThreeRows/Statement.lean`](ThreeRows/Statement.lean) has the definitions and statements, with Mathlib definitions only. [`Check.lean`](Check.lean) has the theorems and prints the axioms they use.

    lake exe cache get
    lake build

## A second term

[`Stability.lean`](Stability.lean) proves Theorem 10.1 of the first paper above. It was Theorem 1.1 of *Four rows: stability of the ring* ([PDF](../paper/four-rows.pdf)). Every label has conflicts of total weight at most 1, *W* is the total weight of the wedges (a label and two labels in two other rows in conflict with it), and *T* that of the triangles.

| Lean name | Statement |
|---|---|
| `FourStability.four_row_stability` | *Z* ≥ 2 + 2(4 − *e*) + (3/4)(*W* − *T*) for four full rows. |
| `FourStability.triangle_le` | 3 *T* ≤ *W*, so the last term is at least *W*/2. |

The statements and the definitions of *W* and *T* are in [`Stability/System.lean`](Stability/System.lean). `Core.lean` has the inequalities for one conflict and for finite sums, `Host.lean`, `Edges.lean` and `Count.lean` the counting in a system. This part is not in the Comparator files.

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. The proofs use neither `sorry` nor `native_decide`. [`FourRowsChallenge.lean`](FourRowsChallenge.lean) has seven of the eight theorems without proofs, all except the elementary `surplus_condition`. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine: `lake comparator --config comparator.json`. They were written by AI agents, and no person has reviewed them.
