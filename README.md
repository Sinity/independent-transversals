# Counting independent transversals at twice the maximum degree

Split the vertices of a graph of maximum degree *d* into *n* parts of 2*d* vertices. An *independent transversal* picks one vertex from every part, no two of them adjacent. How many are there at least? The papers call the parts *rows* and the vertices *labels*.

![The ring for n = 6, d = 2: six parts of four vertices in a cycle, facing halves joined completely, one independent transversal circled](paper/ring.svg)

In the ring there are 2*d*<sup>*n*</sup>: each chosen vertex "points" to the neighbouring part its half faces, two vertices pointing at each other conflict, so all choices point clockwise (circled) or all anticlockwise.

**The conjecture.** Buys, Kang and Ozeki conjectured that there are always at least 2*d*<sup>*n*</sup>. Cames van Batenburg, Haxell, Kang and Wdowinski state it in this form as Conjecture 4. It is open.

**All graphs.** There are always at least (*d*/10)<sup>*n*</sup> independent transversals, even inside every component of the reconfiguration graph.

**Sharp cases.** The conjecture holds for *d* = 2 and every *n*, and for *n* = 4, 5, 6, 7 and every *d*. In these cases, with *n* ≥ 3, equality holds only for the ring. It also holds for several classes of graphs.

All these results are proved in Lean. More classes, with written proofs, are in [*When are there at least 2d^n independent transversals?*](paper/special-classes.pdf).

## Papers

| Paper | What it proves | Links | Status |
|---|---|---|---|
| [*Counting independent transversals at twice the maximum degree*](paper/independent-transversals.pdf) | Every *d*: at least (*d*/10)<sup>*n*</sup> for all graphs (more than the earlier general bound of Cames van Batenburg, Haxell, Kang and Wdowinski only for *d* ≥ 197), and 2*d*<sup>*n*</sup> for several classes of graphs. | Hexagon [2612.05701](https://hexagonmath.org/2612.05701), Diderot [page](https://projectdiderot.com/papers/927fb74e-c174-4d08-85ed-4d43ee78fc53) | Every theorem in Table 1.1 of the paper is proved in Lean: this project and [`lean-few-rows`](lean-few-rows/). The remark after Theorem 8.8, which combines it with Theorems 6.2 and 9.1, has a written proof. The outside checkers have not been run on Theorems 3.1 and 3.2 with the constant 10, nor on Theorems 6.6 and 8.8. |
| [*Counting independent transversals: maximum degree two, or at most seven rows*](paper/degree-two-or-seven-rows.pdf) | The conjectured bound 2*d*<sup>*n*</sup> for *d* = 2 and every *n*, and for *n* = 4, 5, 6, 7 and every *d*, with equality only for the ring. Contains *Independent transversals at maximum degree two* and *Counting independent transversals of up to seven rows*. | Hexagon [2612.06302](https://hexagonmath.org/2612.06302), Diderot [page](https://projectdiderot.com/papers/f198abd8-21f5-4257-a960-4effc753cb9f) | Theorems 1.1 to 1.3 and the gap above the ring (Theorem 5.2) are proved in Lean: this project, `DegreeTwo`, and [`lean-few-rows`](lean-few-rows/). The outside checkers have not been run on Theorems 1.3 and 5.2. |
| [*Independent transversals under a union condition*](paper/union-transversals.pdf) | Another hypothesis: two adjacent vertices together have at most as many neighbours as a part has vertices. The sharp bound for *n* ≤ 5, the analogous sharp bounds for sets of three and four parts for every *n*, weaker bounds for every *n*. | Hexagon [2612.06339](https://hexagonmath.org/2612.06339), Diderot [page](https://projectdiderot.com/papers/4a1c38a8-60fb-4fa2-b81f-e7a5fddfdf5a) | All numbered theorems are proved in Lean, in [`lean-union`](lean-union/) and [`lean-three-rows`](lean-three-rows/); the examples and some remarks are not. |
| [*Clear rows: a counting conjecture for independent transversals*](paper/clear-rows.pdf) | A stronger conjecture, on the number of parts whose chosen vertex has no conflict: the expected number of sets of *m* such parts is at least C(*n*, *m*)/2<sup>*m*</sup>. True for *n* ≥ 3000*m*, with the case of equality, for *m* ≤ 4, and for several classes of graphs. A natural stronger inequality is false. New in version 5: lower bounds for choices in only *k* of the *n* parts, equal to the count for the ring, for *k* ≤ 5 and for *n* ≥ 8000*k*. Contains *Rows without conflicts* and *Clear sets of rows*; Appendix C gives the old numbers. | Diderot [page](https://projectdiderot.com/papers/9a11cd4e-4d45-41eb-8981-88c0863c1b86) | Proved in Lean, in [`lean-free-rows`](lean-free-rows/) and [`lean-clear-sets`](lean-clear-sets/), except Theorem 5.4, Corollary 6.1, Proposition 7.3 and Section 13, which have written proofs. That the stronger inequality fails already for 1002 parts is an exact computation; Lean has an example with 36,183. |
| [*Independent transversals with soft conflicts: the ring bound for weak conflicts*](paper/soft-conflicts.pdf) | Weak conflicts only; it does not prove the conjecture. A choice with *h* conflicts has the weight (1 − *u*)<sup>*h*</sup>. For 0 < *u* ≤ 1/220 the total weight is least for the ring and only for the ring, for all *n* ≥ 3 and all *d*. The conjecture is the case *u* = 1. | Diderot [page](https://projectdiderot.com/papers/87458aa5-f117-449d-afe0-b0503b560614) | Theorems 1.1 and 1.2 are proved in Lean, in [`lean-soft-conflicts`](lean-soft-conflicts/). No outside checker has been run on them. |
| [*When are there at least 2d^n independent transversals?*](paper/special-classes.pdf) | A table of the classes of graphs for which 2*d*<sup>*n*</sup> is proved, with sources, and seven new classes. For example, it is enough that for every part the largest numbers of neighbours that a vertex of each other part has in it add up to at most 1.47 *d*. | Diderot [page](https://projectdiderot.com/papers/f62d43fa-84f4-47b3-b40d-545274167f1b) | The new theorems (3.1 to 9.1) have written proofs and are not in Lean. The table says for each known class whether it is proved in Lean. |

Also here: [statements](Challenge.lean) and [axiom report](IndependentTransversals.lean) of the main Lean project, [provenance](formalization.yaml), [computations](computations/).

## What is proved in Lean

All starred statements are restated with their definitions in [`Challenge.lean`](Challenge.lean), the input for Comparator. The others are proved in the same build and covered by the axiom report printed by [`IndependentTransversals.lean`](IndependentTransversals.lean).

The complete project, including the finite checks, compiles with Lean and Mathlib 4.37.1, and all theorems in the axiom report use only the three standard axioms. For the present version, the files that have changed and everything that depends on them were compiled anew. The compiled form of the others was reused after Lake had checked that they are unchanged.

The independent checkers NanoDa and con-ron, and Comparator with Lean's own kernel, accepted an earlier version of the project, with all starred statements except `DegreeTwo.gap`, `Transversals.uniform_count_ten` and `component_count_ten`, with everything they depend on and these three axioms only. Since then the proof of `uniform_count` and `component_count` was replaced, and some proofs and certificate tests in `DegreeTwo` changed, but none of the other starred statements. The checkers have not been run on the new version.

| Lean name | Statement |
|---|---|
| `Transversals.uniform_count_ten`\*, `component_count_ten`\* | At least (*d*/10)<sup>*n*</sup> independent transversals, in total and in every component under single-part changes (Theorems 3.1 and 3.2). The proof is in `ConstantTen`. |
| `Transversals.uniform_count`\*, `component_count`\* | The same with (*d*/20)<sup>*n*</sup>, as corollaries. |
| `Transversals.full_exists` | Haxell's theorem for closed families of partial transversals. |
| `Transversals.sparse_count`\* | 2*d*<sup>*n*</sup> if every vertex has at most δ*d* neighbours in each other part, for an absolute δ > 0. |
| `RegularPieces.regular_version`\*, `pieces_version`\* | 2*d*<sup>*n*</sup> if the conflicts lie in pieces of 2*d* labels, each contained in a *d*-regular graph, or satisfying one of two other conditions. |
| `DenseLinks.dense_links`\*, `dense_links_two_components`\*, `dense_links_of_subgraph`\* | 2*d*<sup>*n*</sup> if the groups of parts joined by dense links form a forest; in particular if there are at most two groups. |
| `DenseLinks.two_rows`\* | For a relation between two finite probability spaces with degree at least 1/2 on both sides: a density on it with the right marginals and information at most log 2. |
| `RingLinks.degree_version`\*, `average_version`\*, `weighted_version`\* | 2*d*<sup>*n*</sup> if every part is linked to at most two others, with maximum or average degree at most *d*, and a version for arbitrary probabilities. |
| `CoreRows.bound_of_core`, `blocked_le` | Parts of at least 2*d* vertices are removed one at a time, each of them such that every choice of vertices from the remaining parts blocks at most *d* of its vertices. If every component *C* of the parts left over has at least 2*d*<sup>\|*C*\|</sup> independent transversals, the whole graph has at least 2*d*<sup>*n*</sup> (Theorem 8.8). |
| `OneFreeRow.one_free_row`\* | 2*d*<sup>*n*</sup> if one part is arbitrary and the others, after contracting complete links between *d* and *d* vertices, form trees and groups of at most three parts (Theorem 6.2). |
| `MergeDense.bound_of_merges` | 2*d*<sup>*n*</sup> if one part is arbitrary and the others can be merged in pairs along dense links until every component is a tree or has at most three parts. The arbitrary part may have to satisfy a condition, which depends on the costs of the merges (Theorem 6.6). |
| `MergeDense.merge_of_complete`, `merge_of_regular`, `merge_of_le`, `merge_of_cut`, `merge_of_le_three`, `merge_of_dense` | The costs of a merge for the kinds of links in Table 6.1. |
| `OneFreeRow.two_labels`\* | For at most four parts and vertices *x*, *y* in different parts: if *N* and *N*' independent transversals contain *x* and *y*, then *N* *N*' ≥ *d*<sup>2*n*−2</sup> and *N* + *N*' ≥ 2*d*<sup>*n*−1</sup> (Theorem 6.4). |
| `ShortRows.short_rows`\*, `through_every_label`\* | At least *k* *d*<sup>*n*−1</sup>/14000<sup>*n*</sup> for parts of at most 2*d* vertices with at least 2*d*(*n*−1) + *k* in all; and at least (*d*/14000)<sup>*n*−1</sup> through every vertex if all parts have 2*d* (Theorem 3.3). |
| `TwinHalves.twin_halves`\*, `twin_halves_all_but_two`\* | 2*d*<sup>*n*</sup> if the parts without a twin half (*d* vertices with the same neighbours in other parts) form at most two groups joined by dense links, and no two of the twin halves are completely joined (Theorem 5.4). |
| `WeakLinks.bounded_density`\* | The density of `DenseLinks.two_rows` can be chosen at most 4, with less information if few pairs are unrelated (Theorem 7.5). |
| `WeakLinks.blocks_with_weak_links`\* | A lower bound by entropies for parts divided into blocks of bounded size, if every vertex has at most δ*d* neighbours in each part of another block (Theorem 7.4). |
| `WeakLinks.small_groups`\* | 2*d*<sup>*n*</sup> for more than *k* parts, if the heavy links join them into groups of at most *k* parts and, after contracting the dense links, the other heavy links form a forest; how weak the remaining links must be depends on *k* (Theorem 7.3). |
| `NestedHalves.nested_halves`\* | 2*d*<sup>*n*</sup> if all but at most seven parts split into halves of *d* vertices with nested neighbourhoods (Theorem 8.4). |
| `AverageDegree.average_degree_count`\*, `average_degree_sharp`\* | At least about (4*d*/e)<sup>*n*</sup> for parts of size 2*d* with average degree at most *d* and only a small fraction of *d* neighbours of a vertex in any one other part; a version for parts of size *cd*, *c* > 1; and examples showing that the base is best possible (Theorem 7.2). |
| `TwoChoices.two_choices`\*, `two_solutions`\* | *n* parts of two vertices each and conflicts with values in [0, 1], at most \|*S*\| in sum inside every set *S* of parts: the choices, weighted by the products of 1 minus the conflicts, have sum at least 2. In particular a 2-CNF formula with at most \|*S*\| clauses inside every set *S* of variables, each clause on two different variables, has at least two solutions (Theorem E.1). |
| `NoOverlap.no_overlap`\* | 2*d*<sup>*n*</sup> if any two neighbours of a vertex that lie in different parts are adjacent (Theorem 8.5). |
| `Transversals.independent_half_count`\*, `Half.with_correction` | 2*d*<sup>*n*</sup> + *e* *d*<sup>*n*−2</sup> if each part contains *d* vertices independent across parts. |
| `Transversals.coins`\*, `Elimination.eliminate` | Product of pairwise nonconflict factors ≤ P(no heads) + P(no tails) (the all-abstain outcome counts twice), and the elimination of a part with two choices in the weighted setting. |
| `Transversals.Batch.avoidance_bound`, `exists_load_rate`; `Transversals.Switch.*` | Conditional moment bounds; a product bound for simultaneous switches. |
| `DegreeTwo.bound`\*, `sharp_iff_ring`\* | *d* = 2, every *n*: at least 2<sup>*n*+1</sup>, and for *n* ≥ 3 equality exactly for the rings. |
| `DegreeTwo.gap`\* | *d* = 2, *n* ≥ 3: every graph other than a ring has at least (1 + 2<sup>−13</sup>) 2<sup>*n*+1</sup> independent transversals. |
| `DegreeTwo.catalogue`\* | The same bound in the definitions of Left to Solve. |
| `DegreeTwo.listColouring_lower`\*, `listColouring_gt`\* | With lists of four colours, each colour of a vertex in the lists of at most two neighbours, there are at least 2<sup>*n*+1</sup> proper colourings, and more for *n* ≥ 3. |
| `DegreeTwo.larger_rows`, `four_classes` | Two consequences. If the parts have *r*<sub>*i*</sub> ≥ 4 vertices and every vertex has at most two neighbours in other parts, there are at least 2<sup>*n*+1</sup> ∏ *r*<sub>*i*</sub>/4 independent transversals. For even *d* there are at least 2*d*<sup>*n*</sup> if every part splits into four classes of *d*/2 vertices, each with edges to at most two classes in other parts. |
| `DegreeTwo.ring_sharp`\* | Rings have exactly 2<sup>*n*+1</sup>. |
| `DegreeTwo.Delete.deletion`, `GroupedDeletion.deletion_grouped`, `Cert.sound` | The deletion inequalities and a sound certificate checker. |
| `DegreeTwo.boundAt_small`, `sharp_iff_ring_small` | *n* ≤ 12, by deletion and counting certificates. |
| `DegreeTwo.Entropy.finiteChecks` | The finite list of inequalities behind the entropy proof for *n* ≥ 13. |
| `PinExample.counterexample`\* | Three parts, *d* = 2: a vertex in only 3 < *d*<sup>*n*−1</sup> independent transversals. |

Only `propext`, `Classical.choice` and `Quot.sound` are used; no `sorry` outside `Challenge.lean`, no added axiom, no `native_decide`.

Six smaller Lake projects stand beside the main one. [`lean-few-rows`](lean-few-rows/) proves at least 2*d*<sup>*n*</sup> for *n* = 4, 5, 6, 7 and every *d*, with equality only for the ring (Theorem 9.1). The main project requires it as a package, because `nested_halves` uses its bounds. [`lean-three-rows`](lean-three-rows/) and [`lean-union`](lean-union/) belong to the paper on the union condition (see below), [`lean-free-rows`](lean-free-rows/) and [`lean-clear-sets`](lean-clear-sets/) to *Clear rows*. [`lean-soft-conflicts`](lean-soft-conflicts/) belongs to the paper on weak conflicts and requires nothing from the others. `lean-clear-sets` requires the main project, because one of its bounds uses `Transversals.uniform_count`. All use only the three standard axioms and are checked by Lean's own kernel. The README files say what independent checkers have accepted there. The Lean proof that the inequality H2 is false (see [Sources and contributions](#sources-and-contributions)) has a repository of its own, [weighted-switches](https://github.com/Sinity/weighted-switches).

[*Avoiding conflicts up to load one half*](https://github.com/Sinity/local-lemma-one-half) ([Hexagon 2612.06371](https://hexagonmath.org/2612.06371)) carries the bound (*d*/20)<sup>*n*</sup> over to independent random variables with any distributions, also in Lean.

## Checking it

```sh
lake exe cache get
lake build                                 # IndependentTransversals.lean prints the axiom report
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1 and every file is a Lean module. The finite checks for *d* = 2 are generated modules in the folders `Data`, `Check`, `Checks` and `Tables` under `DegreeTwo/`. Some need up to about 8 GiB; on a small machine build them a few at a time. The scripts `scripts/export_*.py` write them from the Python checkers, followed by [`scripts/to_module.py`](scripts/to_module.py); regeneration reproduces the checked-in files byte for byte. Lean does not trust them: its kernel recomputes every count and checks every inequality, and the proofs show that the lists are complete.

## Independent programs

These results are also proved in Lean, without the programs, with three exceptions: the third, the graph with *d* = 5 for H2, where Lean uses a larger graph, and the last. Each program rests on exact integer computations and written reductions, described in the paper (Appendix C) or in the README of its directory.

| Result | Command |
|---|---|
| Four to seven parts, every *d*: at least 2*d*<sup>*n*</sup>, equality only for the ring (Theorem 9.1; also Theorem 1.2 of the [paper on maximum degree two or at most seven rows](paper/degree-two-or-seven-rows.pdf), with proofs by hand for *n* = 4 and, except for a check of 1,024 small graphs, for *n* = 5). All of this is also proved in Lean, in [`lean-few-rows`](lean-few-rows/) | in `computations/few-rows`: `gunzip -k full_7.json.gz`, then `python3 symbolic.py 7` and `python3 equality.py 7` (NumPy); independently `python3 second_check.py full_7.json` |
| The inequality for groups of three parts behind Theorem 6.2 (Lemma 6.3(a), Appendix A.2). It is also proved in Lean, in `OneFreeRow/ThreeRows.lean` and `OneFreeRow/FewRows.lean` | `python3 computations/three-rows/check.py`; independently `second_check.py` |
| A graph with *d* = 3 and seven parts in which one part cannot be deleted in an induction (Section 11) | `python3 computations/deleting-a-row/graphb.py` (NumPy) |
| *d* = 2, *n* ≤ 8: an independent second proof | `python3 computations/eight-rows/run.py` (C++20 compiler) |
| The weighted switching inequality H2 is false (*d* = 5, 975 parts). The repository [weighted-switches](https://github.com/Sinity/weighted-switches) proves this in Lean, with a larger graph | `python3 computations/weighted-switches/check.py` |
| Union condition, four and five parts: a stronger inequality for all graphs ([paper](paper/union-transversals.pdf), Theorem 3.2). It gives at least 3*r*<sup>4</sup>/32 and 24*r*<sup>5</sup>/625. All of this is also proved in Lean, without these programs, in [`lean-union`](lean-union/) | in `computations/union`: `python3 four_rows_short_check.py four_rows_short_certificate.json` and `python3 five_rows_short_check.py five_rows_short_certificate.json` |
| Sets of four clear rows, 6 ≤ *n* ≤ 27: the mean number is at least C(*n*, 4)/16 ([paper](paper/clear-rows.pdf), Theorem 5.5). It is also proved in Lean, in [`lean-clear-sets`](lean-clear-sets/) | in `computations/sets-of-rows/certificates`: `python3 check_quadruples_small.py quadruples_6.json quadruples_7.json quadruples_8.json quadruples_9.json quadruples_10_27.json`; independently `check_quadruples_second.py` with the same files |
| The two inequalities for graphs on four and five vertices behind Theorem 13.1 of [*Clear rows*](paper/clear-rows.pdf), which is not in Lean | `python3 computations/sets-of-rows/k-rows/check_k_rows.py` |

Each finishes within a few minutes. [`observations/`](observations/) holds the scripts behind Section 11 of the paper for every *d* (inequality H2 of [open-math-agents#330665](https://github.com/lefttosolve2/open-math-agents/pull/330665), due to Cameron-Lyons, note 2918993, second-smallest counts); they are observations, not proofs.

## A weaker hypothesis: the union condition

The paper [*Independent transversals under a union condition*](paper/union-transversals.pdf) replaces the bound on the degrees. There are *n* parts of *r* vertices, and for every edge *xy* the two neighbourhoods together have at most *r* vertices. The conjecture there is that at least *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> independent transversals exist; this contains van der Waerden's bound for permanents. It is proved for *n* = 2, 3, 4, 5 with the case of equality (Lean-verified, [`lean-three-rows`](lean-three-rows/) and [`lean-union`](lean-union/)). For every *n* the analogous sharp bound holds for the average over all sets of three and of four parts, with the case of equality (Lean-verified, [`lean-union`](lean-union/)). For all *n* the paper has weaker bounds, and it shows that some random independent transversal is uniform in every part. These results, the conjecture for conflicts inside pieces of at most *r* vertices, an entropy form for two parts and for any number of equal parts, and the bound for random vertices of a graph with claw-free components (Theorem 7.3) are Lean-verified too (also in [`lean-union`](lean-union/)). So are a lower bound if few vertices have a high degree (Theorem 5.5) and the sharp bound for the mean number of parts whose vertex has no chosen neighbour (Theorem 8.2). The Lean proofs use only the three standard axioms and are checked by Lean's own kernel. The independent checkers NanoDa and con-ron, and Comparator with Lean's own kernel, accepted all statements of the two projects, 51 and 4, as they were for version 6 of the paper. They have not been run on the thirteen theorems added since then (for Theorems 3.5, 5.5, 8.1 and 8.2). Certificates, programs and tests: [`computations/union`](computations/union/).

## Sources and contributions

- The counting conjecture: Cames van Batenburg, Haxell, Kang and Wdowinski, [arXiv:2611.21966](https://arxiv.org/abs/2611.21966), Conjecture 4; Buys, Kang and Ozeki, [arXiv:2407.04367](https://arxiv.org/abs/2407.04367), Conjecture 3.1. The [Left to Solve problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree) supplies the formal statement used in `Catalogue.lean`.
- The cases *n* = 4 and *n* = 5 are due to BeiningWu (Left to Solve notes 2903030 and 2903033, 19 December 2026), and the small-order counting here builds on these notes. science-prince ([#288](https://github.com/science-prince/ai-math-research-2026/pull/288)) gave another proof for *n* = 4, with a Lean proof of the count, and the equality case for both. The proof for *n* = 4 printed in the paper on at most seven rows is BeiningWu's.
- Two results behind Theorem 8.8 are due to science-prince ([#275](https://github.com/science-prince/ai-math-research-2026/pull/275)): the step for a part linked to one other part, and the bound if every component has at most one cycle.
- The reduction of the conjecture to the weighted switching inequality H2 is due to Cameron-Lyons (note 2918993) and science-prince ([#330665](https://github.com/lefttosolve2/open-math-agents/pull/330665)), both with conditional Lean code. Note 2919008 also shows that H2 cannot be proved one power of *t* at a time: the coefficientwise version fails for two rings of three rows at *d* = 1. H2 itself is false. This is proved in Lean, with a graph of 3953 parts and *d* = 16 ([weighted-switches](https://github.com/Sinity/weighted-switches)). A smaller example, a tree of 975 parts with *d* = 5, violates it for all sufficiently small *t* > 0 by an exact integer computation ([`computations/weighted-switches`](computations/weighted-switches/)). The conjecture itself is not affected.
- The ring is Example 17 of Cames van Batenburg, Haxell, Kang and Wdowinski, [arXiv:2611.21966](https://arxiv.org/abs/2611.21966).
- The example in `PinExample.lean` was described earlier by hjamet (note 2885512); the Lean proof is ours.
- One AI agent carried out the literature audit, and another an independent audit of the degree-two proof.
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5, Opus 5.6) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed.

Code is licensed under Apache-2.0 (`LICENSE`); the paper, figure and prose under CC BY 4.0 (`NOTICE`).
