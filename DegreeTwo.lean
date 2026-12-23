module

public import DegreeTwo.Theorems
public import DegreeTwo.Catalogue
public import DegreeTwo.Consequences

@[expose] public section

/-!
# Independent transversals at maximum degree two

A graph on `n ≥ 1` rows of four labels, in which every label has at most two neighbours, has at
least `2 ^ (n + 1)` independent transversals. For `n ≥ 3` equality holds exactly for the rings.
Every other graph on `n ≥ 3` rows has at least `(1 + 2 ^ (-13)) * 2 ^ (n + 1)`.
The statements are in `Theorems.lean`; the definitions they use are in `Basic.lean`.
`Consequences.lean` has bounds for larger rows and for rows made of four classes.

The proof considers a smallest counterexample.

* **Deleting rows.** `Delete.lean` proves the deletion inequality: replace up to three rows by new
  conflicts between the other rows. `Cert`, `Cover` and `GroupedDeletion` check finite certificates
  for it, and `OneRow.lean`, `Pivots.lean`, `Nine.lean` and `ReceivingRows.lean` derive the local
  restrictions. `Reductions.lean` collects them.
* **At most twelve rows.** `Count`, `Count11` and `Count12` bound the number of transversals by
  linear inequalities between partial transversals; the result is in `SmallOrders.lean`.
* **More rows.** `Entropy` reduces the bound to finitely many inequalities between logarithms and
  checks these with integers.
* **Equality and the gap.** `Equality` shows that a graph other than a ring that attains the bound,
  or for `n ≥ 13` comes within the factor `1 + 2 ^ (-13)` of it, would satisfy the same local
  restrictions.

Paths of notes, such as `nine/README.md`, are relative to `computations/degree-two`. The scripts in
`scripts` write the folders `Data`, `Check` and `Tables` and the files `Tables.lean`, `Consts.lean`,
`Orbit.lean`, `Fam.lean` and `OneRowTable.lean`. The kernel evaluates the finite checks
(`decide +kernel`); no compiled code is trusted.
-/
