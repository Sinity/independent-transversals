# Marked rows in certificates

The paper named below is now part of [*Counting independent transversals: maximum degree two, or at most eight rows*](../paper/degree-two-or-seven-rows.pdf). There its Theorem 1.1 is Theorem 1.5, Theorem 1.2 is Theorem 11.2 and Theorem 3.1 is Theorem 11.1.

Lean proof of Theorems 1.1, 1.2 and 3.1 and Lemma 2.1 of "Eight rows need three marked rows" ([paper](../paper/three-marked-rows.tex)).

The PDF describes the verification available at publication. This supplement extends it.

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
| certificate (1.1) of cost at most n | `Certificate n c` assumes the identity on half-row matchings. The hypothesis in `marked_all` covers all admissible systems. |
| R_q(n, L), formula (3.1) | `R n L q`, a rational number, with `descFactorial` for falling factorials |

**Proof**, as in the paper. `Move.lean` and `Collapse.lean`: different rows are the worst case, by moving one position at a time. `RingSum.lean`: the number of choices in the ring, taken from `T_eq` in `../lean-partial-counts` instead of the generating function in the paper. `Formula.lean`: counting of placements and formula (3.1). The kernel evaluates the numbers in `Main.lean` with `decide +kernel`. No `native_decide`.

**Theorem 1.2** ([proof](Marks/Identity/Theorem.lean)). On eight rows with half-row matchings, the difference F − 2 is a sum of 19 distinct terms with positive coefficients. Each term has at most three marked positions. The statement concerns the restricted systems in the theorem.

* `go` (in [Search.lean](Marks/Identity/Search.lean)) counts placements satisfying prescribed relations. The proof of `go_eq` justifies the bit masks.
* [Data.lean](Marks/Identity/Data.lean) encodes the [19 terms](../computations/three-marked-rows/identity.txt) and 75 types. The kernel checks the tables and the identity on the types with common denominator 107520. The proof does not rely on the Python generator.
* [Sound.lean](Marks/Identity/Sound.lean) proves that the types cover every half-row matching up to renaming. [Value.lean](Marks/Identity/Value.lean) relates the finite counts to F and to the means of the terms. The coefficients in the text file multiply sums divided by symmetries. The Lean coefficients multiply means.

**Outside this formalization.** The 341/112 counterexample to extending the identity and the maximization over L in the table have computational checks. No minimality of 19 is claimed. The unrestricted eight-row bound and equality are now Theorem 1.7 of the [combined paper](../paper/degree-two-or-seven-rows.pdf), with a written proof and [separate integer check](../computations/few-rows/eight/). This Lean project does not verify that theorem; [`lean-few-rows`](../lean-few-rows/Eight.md) does.

From the repository root run `lake env bash lean-three-marked-rows/marks.sh` with the pinned mathlib and Lean 4.37.1. The script prints the definitions, checks the statements and verifies the axiom reports. Run these checks from this directory.

`python3 -I tests/values.py` compares the formula with a direct computation for all terms, n ≤ 7 and all L, and n = 8 with L = 4.

`python3 -IB tests/identity_data.py --check` compares the Lean table with the published coefficients.

`python3 -IB tests/identity_random.py` checks the identity directly on 60 randomly relabelled matchings without using the type list.
