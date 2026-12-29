# Rows filled in layers, in Lean

The paper named below is now divided between two papers. The theorem proved here is Theorem 8.1 of [*Counting independent transversals at twice the maximum degree*](../paper/independent-transversals.pdf). The numbers below are those of the [earlier paper](../paper/special-classes.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proof of Theorem A of *When are there at least 2d^n independent transversals?* ([PDF](../paper/special-classes.pdf)). This Lake project uses [`lean-weighted-classes`](../lean-weighted-classes/), and Lean and Mathlib 4.37.1.

A graph has *n* rows of 2*d* labels; edges inside a row play no role. *N* is the number of independent transversals. For two rows *j* and *i*, every label of row *j* has at most *D<sub>ji</sub> d* neighbours in row *i*. The rows are divided into layers. For a row *i* let *e<sub>i</sub>* be the sum of *D<sub>ji</sub>* over the rows *j* in earlier layers, and *f<sub>i</sub>* the sum over the other rows of its own layer. *D<sub>ji</sub>* ≤ 1 is assumed only for two rows of the same layer.

Let Γ(*e*, *f*) be (log(2 − *e*) + log(2 − *e* − *f*))/2 for *f* ≤ 1, and (log(2 − *e*) + log(2 − *e* − *f*))/3 + (log(1 − *e*) + log(3 − *e* − *f*))/6 for *f* > 1. In Lean this is `rowGain`.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem A(a), no core | `layers` | If *e<sub>i</sub>* + *f<sub>i</sub>* < 2 for every row, then *N* ≥ *d*<sup>*n*</sup> exp(Σ Γ(*e<sub>i</sub>*, *f<sub>i</sub>*)). |
| Theorem A(a) | `layers_core` | The same for the rows outside a set *M* that is filled first, with the number of independent transversals of *M* as a factor. The links from *M* count in *e<sub>i</sub>*. |
| Theorem A(b), the layers | `exists_layers` | If every nonempty set of rows contains a row *i* for which the *D<sub>ji</sub>* from the other rows of the set add up to at most *k*, there are layers with *e<sub>i</sub>* + *f<sub>i</sub>* ≤ *k* for every row. |
| Theorem A(b), the bound | `layers_closed` | If *e<sub>i</sub>* + *f<sub>i</sub>* ≤ *k* < 2 for every row, and *E* and *F* are the sums of all *e<sub>i</sub>* and all *f<sub>i</sub>*, then *N* ≥ (2*d*)<sup>*n*</sup> ((2 − *k*)/2)<sup>*E*/*k*</sup> (e<sup>Γ(0, *k*)</sup>/2)<sup>*F*/*k*</sup>. |

All names are in the namespace `CheckLayeredRows`. [`CheckLayeredRows.lean`](CheckLayeredRows.lean) has the statements with Mathlib definitions only. In `LayeredRows`, `Order` proves part (a) and the existence of the layers, and `Closed` the closed form.

Not in Lean: the condition on *E* and *F* after Theorem A, which gives 2*d*<sup>*n*</sup>, and the comparison with the theorem of Lin and Mudrock in Section 3.2.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside [`LayeredRowsChallenge.lean`](LayeredRowsChallenge.lean), which has the statements without proofs. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine. The proofs were written by AI agents, and no person has reviewed them.
