# Marked rows in certificates

Lean proof of Theorems 1.1 and 3.1 and Lemma 2.1 of "Eight rows need three marked rows" ([paper](../paper/three-marked-rows.tex)).

**Statements** (`Marks/General.lean`, `Marks/Main.lean`)
* `marked` (Theorem 3.1): let 2 ≤ L ≤ n, c > 0 and R(n, L, q') ≥ 1 for all q' < q. Suppose F − c = Σ a_i E[term_i] with a_i ≥ 0 and terms of cost at most n holds for all half-row matchings with n rows. Then some term with a_i > 0 has no conflict pairs and has marked positions in at least q rows.
* `marked_all`: the same for an identity assumed for all systems with loads at most 1/2, as in the paper. This hypothesis is stronger, so `marked` implies it.
* `three_marked`, `three_marked_all` (Theorem 1.1): n = 8, three marked rows.
* `marked_table`: for n = 4, 7, 8, 11, 13, 20, 40, 100 at least 1, 2, 3, 4, 5, 8, 16, 44 marked rows are needed.
* `ring_ge`: a term without conflicts, of cost at most n and with q marked rows, has mean at least 2^(1−L) R(n, L, q) on the ring of L rows with n − L free rows. `W_eq`: equality if the other n − 2q positions are in different rows, stated for the sum over placements `W`. `val_ring_free` relates `W` to the mean.
* `values`: R(8, 4, q) = 1, 19/14, 73/70, 18/35, 4/35.

| Paper | Lean |
|---|---|
| system with n rows | `Sys n V`: labels (i, v), weights p i v ≥ 0 with sum 1 per row, symmetric conflicts between different rows |
| m(x), F | `Sys.load`, `Sys.F` = 2ⁿ·Pr(no conflict) |
| pattern H, positions, factors s = 1 − 2m | `Term`: k positions in rows that may repeat, a set of pairs of positions, t marks that may repeat |
| 1_H, random order of the rows | `Sys.valAt`, `Sys.val`: the pairs i < j in conflict are exactly the pairs of the pattern, mean over all n! placements |
| cost k + t, half-row matching | `Term.cost`, `Sys.HalfMatching` |
| certificate (1.1) of cost at most n | `Certificate n c` |
| R_q(n, L), formula (3.1) | `R n L q`, a rational number, with `descFactorial` for falling factorials |

**Proof**, as in the paper. `Move.lean` and `Collapse.lean`: different rows are the worst case, by moving one position at a time. `RingSum.lean`: the number of choices in the ring, taken from `T_eq` in `../lean-partial-counts` instead of the generating function in the paper. `Formula.lean`: counting of placements and formula (3.1). Only the numbers in `Main.lean` are evaluated by the kernel (`decide +kernel`). No `native_decide`.

**Not covered.** Theorem 1.2 (the identity with 19 terms) and the example with 341/112. That a certificate for half-row matchings exists for n = 8 and c = 2 is Theorem 1.2 and is only checked by the paper's Python program. That no other L gives a larger number in the table is checked by `tests/values.py`, not in Lean. Nothing here bounds F for eight rows.

From the repository root run `lake env bash lean-three-marked-rows/marks.sh` with the pinned mathlib and Lean 4.37.1. The script prints the definitions, checks the statements and verifies the axiom reports. Run the independent test below from this directory.
`python3 -I tests/values.py` compares the formula with a direct computation for all terms, n ≤ 7 and all L, and n = 8 with L = 4.
