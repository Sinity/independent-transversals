# Rows without conflicts, in Lean

Lean 4 proofs for the paper *Clear rows: a counting conjecture for independent transversals* ([PDF](../paper/clear-rows.pdf)). They cover its Sections 3 to 5, 11 and 12 and Appendices A and B; the other theorems are in [`lean-clear-sets`](../lean-clear-sets/). The project has the name of an earlier paper, which is now part of this one. This is a Lake project of its own, separate from the project in the main folder. It uses Lean and Mathlib 4.37.1.

There are *n* rows of labels, and a probability distribution on the labels of every row. Labels of different rows may be in conflict. One label is chosen from each row, independently. The *load* of a label is the total weight of its conflicts in the other rows. A row is *clear* if its chosen label is in conflict with no other chosen label, and *simple* if each of its labels has conflicts in at most one other row. An *arbitrary* row need not be simple. Unless the table says otherwise, all loads are at most 1/2.

## Statements

[`RowsWithoutConflicts.lean`](RowsWithoutConflicts.lean) contains the statements, written with Mathlib definitions only, and prints the axioms they use. All names are in the namespace `RowsWithoutConflicts`. Labels of weight 0 are allowed, and the conditions ignore them. All rows take their labels from one common finite set, so a label may occur in several rows; no label is in conflict with itself. The systems of the paper, with different labels in different rows, are a special case.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 3.1 | `choose_le` | If all rows are simple, the mean number of sets of *m* clear rows is at least C(*n*, *m*)/2<sup>*m*</sup> for *m* < *n*. |
| | `two_div_le` | For simple rows there is no conflict with probability at least 2/2<sup>*n*</sup>. |
| | `coeff_le` | Both together: if *u* is the number of clear rows, E(1 + *z*)<sup>*u*</sup> ≥ (1 + *z*/2)<sup>*n*</sup> + (*z*/2)<sup>*n*</sup> in every coefficient. |
| Theorem 4.1 | `coeff_le_of_pairCondition`, `choose_le_of_pairCondition` | The same bounds under a condition on the probabilities of a conflict between two rows. The loads need not be at most 1/2. |
| | `pairCondition_of_sqrt` | A simple case of this condition. |
| Theorem 4.2 | `coeff_le_of_average_load`, `choose_le_of_average_load` | If for every row the probabilities of a conflict with the other rows have sum at most 1/4, the mean number of sets of *m* clear rows is at least (1 + *m*/*n*) C(*n*, *m*)/2<sup>*m*</sup>. There is no condition on single labels. |
| Theorem 5.1 | `choose_two_le` | The bound C(*n*, 2)/4 for sets of two rows, for all systems. |
| Theorem 5.2 | `choose_le_of_components` | The bound for every *m*, if every connected component has at most five rows. |
| Theorem 5.3 | `choose_three_le` | The bound C(*n*, 3)/8 for sets of three rows, for all systems with *n* ≥ 4. |
| Section 1, unions | `choose_le_union` | The bound for all *m* passes to unions without conflicts between the parts. |
| Theorem A.1 | `label_le` | One arbitrary row, the others simple, *n* ≥ 4: a bound for every label *x* of the arbitrary row. It is (A.1) multiplied by the weight of *x*. |
| | `two_div_le_of_one_arbitrary` | At least 2/2<sup>*n*</sup> for one arbitrary row and every *n*. |
| Lemma A.2 | `field_le` | A bound for simple rows in which some labels are forbidden, *n* ≥ 3. |
| Theorem B.1 | `two_div_le_of_light` | At least 2/2<sup>*n*</sup> for two arbitrary rows, if there is no heavy pair among the others. |
| Theorem B.2 | `link_mul_le`, `two_div_le_of_quarter` | Two arbitrary rows that are in conflict with probability *c*, *n* ≥ 5: at least 4*c* · 2/2<sup>*n*</sup>, and so 2/2<sup>*n*</sup> for *c* ≥ 1/4. |
| Theorem B.3 | `two_div_le_of_groups` | *N* ≥ 1 simple rows and any number of arbitrary rows, no conflicts inside the two groups: there is no conflict with probability at least 2/4<sup>*N*</sup>, if each arbitrary row is in conflict with at most two simple rows. |
| | `two_div_le_of_three_simple` | The same bound for *N* ≤ 3, without this condition. |
| Theorem B.4 | `two_div_le_of_groups_except_one` | Theorem B.3 also holds if one arbitrary row is in conflict with any number of simple rows. |
| Theorem 11.1 | `loss_le_gain` | In the ring, *n* ≥ 3: the loss from one added conflict between two rows is at most 3/4 of the gain when one conflict of the ring is removed, in every coefficient. |
| Theorem 11.2 | `coeff_le_of_nearRing`, `choose_le_of_nearRing`, `two_div_le_of_nearRing` | The bounds of Theorem 3.1 for systems near the ring: each label is in conflict with at least the part 1 − ε of the half that belongs to it in the ring, for ε ≤ 4/(7*n*(*n* − 1)). Other conflicts are arbitrary. |
| | `adj_iff_of_nearRing` | If one of these coefficients, for 1 ≤ *m* ≤ *n*, attains the bound, the conflicts between labels of positive weight are those of the ring. |
| Theorem 11.3 | `two_div_le_of_fewAdded` | Each row consists of two halves of weight 1/2, and *n* ≥ 3. If for every label the conflicts that are not in the ring have weight at most 1/1000, there is no conflict with probability at least 2/2<sup>*n*</sup>. Any number of conflicts of the ring may be missing. |
| | `add_div_le_of_fewAdded` | The stronger bound (2 + *r*/3)/2<sup>*n*</sup>. Here *r* is the sum over the *n* pairs of halves in conflict in the ring of min(1/500, four times the weight of the missing conflicts). |
| | `adj_iff_of_fewAdded` | If the bound 2/2<sup>*n*</sup> is attained, the conflicts between labels of positive weight are those of the ring. |
| Theorem 12.1 | `ineqD_iff`, `two_div_le_of_ineqD`, `ineqD_union` | The two forms of the inequality (D), the bound 2/2<sup>*n*</sup> that follows from it, and unions. |
| Section 12 | `le_variance` | If all loads are exactly 1/2, the number of conflicts has variance at least *n*/16. |
| Theorem 12.2 | `ineqD_of_components`, `two_div_le_of_components` | (D) and the bound, if every connected component has at most five rows. |
| Theorem 12.3 | `exists_trees`, `not_ineqD`, `no_polynomial` | Systems with (106 · 4<sup>*k*</sup> + 5)/3 rows in which exactly one conflict is at least 9 · 2<sup>2<sup>*k*</sup></sup> times as likely as none. So (D) is false, also with any polynomial in *n* in place of *n*². |

## How it works

| Folder in `ClearRows` | Content |
|---|---|
| `Systems` | What all parts share: means, loads, conflicts between two rows, connected components, sums over matchings. |
| `Links` | The lower bound for the matching polynomial of the conflict probabilities, and Theorems 4.1 and 4.2. Theorem 3.1 is a case of Theorem 4.1. |
| `Blocked`, `Light` | Lemma A.2 with Theorems A.1 and B.2, and Theorem B.1. |
| `Groups` | Theorem B.3: a sum over matchings of the simple rows, compared with the one in Theorem 4.1. For at most three simple rows, and for Theorem B.4, the label of one arbitrary row is fixed; Theorem B.4 then uses the bound behind Lemma A.2. |
| `NearRing` | Theorems 11.1 and 11.2: a transfer matrix for the places between neighbouring rows. |
| `RingBlocks` | Theorem 11.3: the rows are divided into blocks of four to seven rows, and a recursion over the blocks counts choices without conflicts that follow the ring in each block with at most one defect. |
| `Certificates` | The checker for certificates and its meaning. |
| `Sets`, `Pairs` | Theorem 5.2 and unions, and Theorem 5.1. |
| `Triples` | Theorem 5.3, with a checker of its own. |
| `Flow`, `Trees` | The inequality (D), and the trees that refute it. |

**Certificates.** For at most five rows, Theorems 5.2 and 12.2 write a polynomial as a sum of nonnegative terms, found by linear programming. The files are in `certificates`, and `scripts/generate.py` writes them as Lean data; its header describes the format. Neither the data nor the script is trusted: Lean's kernel multiplies out all terms and compares the coefficients. `native_decide` is not used.

Theorem 5.3 has four certificates of the same kind, `triples_4.json` to `triples_7.json`. The last one holds for all *n* ≥ 7: its coefficients are polynomials in *n* − 7. For *n* = 4, 5, 6 the kernel also checks a bound for all conflict graphs on *n* vertices, at most 2<sup>15</sup>. `scripts/generate_triples.py` writes the Lean data.

## Checking it

    lake exe cache get
    lake build
    lake comparator --config comparator.json

With Mathlib already compiled, the build took four and a half minutes on our computer with `LEAN_NUM_THREADS=2` and up to 7 GB of memory. Without this setting several certificates are checked at once, and up to 12 GB were in use. It ends with the axiom report of `RowsWithoutConflicts.lean`. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [`Challenge.lean`](Challenge.lean) has the same definitions and statements with `sorry`, as the input for Comparator.

The proofs are checked by Lean's own kernel. The independent checkers NanoDa and con-ron accepted all 38 theorems listed in [`comparator.json`](comparator.json), with everything they depend on, and so did Comparator with Lean's own kernel. The proofs were written by AI agents, and no person has reviewed them.
