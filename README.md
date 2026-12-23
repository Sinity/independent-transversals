# Counting independent transversals at twice the maximum degree

[Paper for every *d* (PDF)](paper/independent-transversals.pdf) · [Paper for *d* = 2 (PDF)](paper/degree-two-transversals.pdf) · [Note on four to seven rows (PDF)](paper/up-to-seven-rows.pdf) · [Paper on the union condition (PDF)](paper/union-transversals.pdf) · [Statements](Challenge.lean) · [Lean proofs](IndependentTransversals.lean) · [Provenance](formalization.yaml) · [Computations](computations/)

Published: the paper for every *d* at [Hexagon 2612.05701](https://hexagonmath.org/2612.05701) and [Diderot](https://projectdiderot.com/papers/e0dbe877-754d-4dd5-ad66-0c2bd3f6df7b), the paper for *d* = 2 at [Hexagon 2612.06326](https://hexagonmath.org/2612.06326) and [Diderot](https://projectdiderot.com/papers/9c9ea057-7c50-4a7f-8a72-565e2088a906), the note on four to seven rows at [Hexagon 2612.06302](https://hexagonmath.org/2612.06302) and [Diderot](https://projectdiderot.com/papers/9093a4c7-969a-47ef-838d-e8c1ab5a1db7), the paper on the union condition at [Hexagon 2612.06339](https://hexagonmath.org/2612.06339) and [Diderot](https://projectdiderot.com/papers/131c3668-07e3-465b-afe9-4292d4ca3ab8).

Split the vertices of a graph of maximum degree *d* into *n* parts of size 2*d*. **There are always at least (*d*/20)<sup>*n*</sup> independent transversals, even inside every component of the reconfiguration graph (Lean-verified).** For *d* = 2 there are at least 2<sup>*n*+1</sup>, and for *n* ≥ 3 equality holds only for the ring (Lean-verified). For *n* = 4, 5, 6 and every *d* there are at least 2*d*<sup>*n*</sup>, and equality holds only for the ring (Lean-verified, in the separate project [`lean-few-rows`](lean-few-rows/)). The same holds for *n* = 7 (computer-assisted, not in Lean). The sharp bound also holds for several classes of graphs. Table 1.1 of the paper says for each theorem whether it is proved in Lean, uses a computation, or has a written proof only. Buys, Kang and Ozeki conjectured 2*d*<sup>*n*</sup> in general; Cames van Batenburg, Haxell, Kang and Wdowinski state it in this form as Conjecture 4.

![The ring for n = 6, d = 2: six parts of four vertices in a cycle, facing halves joined completely, one independent transversal circled](paper/ring.svg)

The ring attains 2*d*<sup>*n*</sup>: each chosen vertex "points" to the neighbouring part its half faces, two vertices pointing at each other conflict, so all choices point clockwise (circled) or all anticlockwise.

## What is proved in Lean

All starred statements are restated with their definitions in [`Challenge.lean`](Challenge.lean), the input for Comparator. The others are proved in the same build and covered by the axiom report printed by [`IndependentTransversals.lean`](IndependentTransversals.lean).

The complete project, including the finite checks, compiles with Lean and Mathlib 4.37.1, and all theorems in the axiom report use only the three standard axioms. For version 5 of the paper the 121 Lean files outside the part `DegreeTwo` were compiled anew; the 755 files of `DegreeTwo` have not changed, and their compiled form was reused after Lake had recomputed all checksums.

The independent checkers NanoDa and con-ron have both accepted the proofs of all 25 starred statements, with everything they depend on and these three axioms only. Comparator, with Lean's own kernel, has accepted the seven statements whose proofs are new or changed in version 5: `one_free_row`, `average_degree_count`, `average_degree_sharp`, `no_overlap`, `sparse_count`, `pieces_version` and `regular_version`. At first it rejected `one_free_row`, because the universe parameters had other names in `Challenge.lean` than in the proof; `Challenge.lean` is corrected, and the proof did not change. Its run on the other 18 statements has not finished yet; the result will be added here.

| Lean name | Statement |
|---|---|
| `Transversals.uniform_count`\*, `component_count`\* | At least (*d*/20)<sup>*n*</sup> independent transversals, in total and in every component under single-part changes. |
| `Transversals.full_exists` | Haxell's theorem for closed families of partial transversals. |
| `Transversals.sparse_count`\* | 2*d*<sup>*n*</sup> if every vertex has at most δ*d* neighbours in each other part, for an absolute δ > 0. |
| `RegularPieces.regular_version`\*, `pieces_version`\* | 2*d*<sup>*n*</sup> if the conflicts lie in pieces of 2*d* labels, each contained in a *d*-regular graph, or satisfying one of two other conditions. |
| `DenseLinks.dense_links`\*, `dense_links_two_components`\*, `dense_links_of_subgraph`\* | 2*d*<sup>*n*</sup> if the groups of parts joined by dense links form a forest; in particular if there are at most two groups. |
| `DenseLinks.two_rows`\* | For a relation between two finite probability spaces with degree at least 1/2 on both sides: a density on it with the right marginals and information at most log 2. |
| `RingLinks.degree_version`\*, `average_version`\*, `weighted_version`\* | 2*d*<sup>*n*</sup> if every part is linked to at most two others, with maximum or average degree at most *d*, and a version for arbitrary probabilities. |
| `OneFreeRow.one_free_row`\* | 2*d*<sup>*n*</sup> if one part is arbitrary and the others, after contracting the dense links, form trees and groups of at most three parts (Theorem 6.2). |
| `AverageDegree.average_degree_count`\*, `average_degree_sharp`\* | At least about (4*d*/e)<sup>*n*</sup> for parts of size 2*d* with average degree at most *d* and only a small fraction of *d* neighbours of a vertex in any one other part; a version for parts of size *cd*, *c* > 1; and examples showing that the base is best possible (Theorem 7.2). |
| `NoOverlap.no_overlap`\* | 2*d*<sup>*n*</sup> if any two neighbours of a vertex that lie in different parts are adjacent (Theorem 8.5). |
| `Transversals.independent_half_count`\*, `Half.with_correction` | 2*d*<sup>*n*</sup> + *e* *d*<sup>*n*−2</sup> if each part contains *d* vertices independent across parts. |
| `Transversals.coins`\*, `Elimination.eliminate` | Product of pairwise nonconflict factors ≤ P(no heads) + P(no tails) (the all-abstain outcome counts twice), and the elimination of a part with two choices in the weighted setting. |
| `Transversals.Batch.avoidance_bound`, `exists_load_rate`; `Transversals.Switch.*` | Conditional moment bounds; a product bound for simultaneous switches. |
| `DegreeTwo.bound`\*, `sharp_iff_ring`\* | *d* = 2, every *n*: at least 2<sup>*n*+1</sup>, and for *n* ≥ 3 equality exactly for the rings. |
| `DegreeTwo.catalogue`\* | The same bound in the definitions of Left to Solve. |
| `DegreeTwo.listColouring_lower`\*, `listColouring_gt`\* | With lists of four colours, each colour of a vertex in the lists of at most two neighbours, there are at least 2<sup>*n*+1</sup> proper colourings, and more for *n* ≥ 3. |
| `DegreeTwo.ring_sharp`\* | Rings have exactly 2<sup>*n*+1</sup>. |
| `DegreeTwo.Delete.deletion`, `GroupedDeletion.deletion_grouped`, `Cert.sound` | The deletion inequalities and a sound certificate checker. |
| `DegreeTwo.boundAt_small`, `sharp_iff_ring_small` | *n* ≤ 12, by deletion and counting certificates. |
| `DegreeTwo.Entropy.finiteChecks` | The finite list of inequalities behind the entropy proof for *n* ≥ 13. |
| `PinExample.counterexample`\* | Three parts, *d* = 2: a vertex in only 3 < *d*<sup>*n*−1</sup> independent transversals. |

Only `propext`, `Classical.choice` and `Quot.sound` are used; no `sorry` outside `Challenge.lean`, no added axiom, no `native_decide`.

Three smaller Lake projects stand beside the main one and are not part of its build. [`lean-few-rows`](lean-few-rows/) proves at least 2*d*<sup>*n*</sup> for *n* = 4, 5, 6 and every *d*, with equality only for the ring; the case of equality was added after version 2 of the [note](paper/up-to-seven-rows.pdf), which says that it is not in Lean. [`lean-three-rows`](lean-three-rows/) and [`lean-union`](lean-union/) belong to the paper on the union condition (see below). All use only the three standard axioms and are checked by Lean's own kernel; independent checkers have not been run on them.

[*Avoiding conflicts up to load one half*](https://github.com/Sinity/local-lemma-one-half) ([Hexagon 2612.06371](https://hexagonmath.org/2612.06371)) carries the bound (*d*/20)<sup>*n*</sup> over to independent random variables with any distributions, also in Lean.

## Checking it

```sh
lake exe cache get
lake build                                 # IndependentTransversals.lean prints the axiom report
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1 and every file is a Lean module. The finite checks for *d* = 2 are generated modules in the folders `Data`, `Check`, `Checks` and `Tables` under `DegreeTwo/`. Some need up to about 8 GiB; on a small machine build them a few at a time. The scripts `scripts/export_*.py` write them from the Python checkers, followed by [`scripts/to_module.py`](scripts/to_module.py); regeneration reproduces the checked-in files byte for byte. Lean does not trust them: its kernel recomputes every count and checks every inequality, and the proofs show that the lists are complete.

## Computer-assisted results

These are **not** Lean-verified, except where the table says so. Each rests on exact integer computations and written reductions, described in the paper (Appendix C) and in the README of each directory.

| Result | Command |
|---|---|
| Four to seven parts, every *d*: at least 2*d*<sup>*n*</sup>, equality only for the ring (Theorem 9.1; also in the [note](paper/up-to-seven-rows.pdf), on [Hexagon](https://hexagonmath.org/2612.06302) and [Diderot](https://projectdiderot.com/papers/9093a4c7-969a-47ef-838d-e8c1ab5a1db7), with a proof by hand for *n* = 4). For four, five and six parts all of this is also proved in Lean, in [`lean-few-rows`](lean-few-rows/) | in `computations/few-rows`: `gunzip -k full_7.json.gz`, then `python3 symbolic.py 7` and `python3 equality.py 7` (NumPy); independently `python3 second_check.py full_7.json` |
| The inequality for groups of three parts behind Theorem 6.2 (Lemma 6.3(a), Appendix A.2; Theorem 6.2 itself is also proved in Lean, without these programs) | `python3 computations/three-rows/check.py`; independently `second_check.py` |
| A graph with *d* = 3 and seven parts in which one part cannot be deleted in an induction (Section 11) | `python3 computations/deleting-a-row/graphb.py` (NumPy) |
| *d* = 2, *n* ≤ 8: an independent second proof | `python3 computations/eight-rows/run.py` (C++20 compiler) |
| Union condition, five parts: at least 24*r*<sup>5</sup>/625, with the case of equality; four parts: the case of equality ([paper](paper/union-transversals.pdf), Theorem 1.2; the bound 3*r*<sup>4</sup>/32 for four parts is proved in Lean, in [`lean-union`](lean-union/)) | in `computations/union`: `python3 symbolic_check.py four_rows_certificate.json`, `python3 symbolic5.py five_rows_certificate.json` and `python3 equality_check.py four_rows_certificate.json five_rows_certificate.json` (NumPy) |

Each finishes within a few minutes. [`observations/`](observations/) holds the scripts behind Section 11 of the paper for every *d* (inequality H2 of [open-math-agents#330665](https://github.com/lefttosolve2/open-math-agents/pull/330665), due to Cameron-Lyons, note 2918993, second-smallest counts); they are observations, not proofs.

## A weaker hypothesis: the union condition

The paper [*Independent transversals under a union condition*](paper/union-transversals.pdf) replaces the bound on the degrees. There are *n* parts of *r* vertices, and for every edge *xy* the two neighbourhoods together have at most *r* vertices. The conjecture there is that at least *r*<sup>*n*</sup> *n*!/*n*<sup>*n*</sup> independent transversals exist; this contains van der Waerden's bound for permanents. It is proved for *n* = 3 (Lean-verified, [`lean-three-rows`](lean-three-rows/)), for *n* = 4 (the bound Lean-verified, [`lean-union`](lean-union/); the case of equality with an exact computation), and for *n* = 5 with an exact computation. For all *n* the paper has weaker bounds, and it shows that some random independent transversal is uniform in every part. These results, the conjecture for conflicts inside pieces of at most *r* vertices, and an entropy form for two parts and for any number of equal parts are Lean-verified too (also in [`lean-union`](lean-union/)). One further result, on claw-free graphs (Theorem 7.3), has a written proof and is **not** verified in Lean. The Lean proofs use only the three standard axioms and are checked by Lean's own kernel; independent checkers have not been run on them. Certificates, programs and tests: [`computations/union`](computations/union/).

## Sources and contributions

- The counting conjecture: Cames van Batenburg, Haxell, Kang and Wdowinski, [arXiv:2611.21966](https://arxiv.org/abs/2611.21966), Conjecture 4; Buys, Kang and Ozeki, [arXiv:2407.04367](https://arxiv.org/abs/2407.04367), Conjecture 3.1. The [Left to Solve problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree) supplies the formal statement used in `Catalogue.lean`.
- The cases *n* = 4 and *n* = 5 are due to BeiningWu (Left to Solve notes 2903030 and 2903033, 19 December 2026), and the small-order counting here builds on these notes. science-prince ([#288](https://github.com/science-prince/ai-math-research-2026/pull/288)) gave another proof for *n* = 4, with a Lean proof of the count, and the equality case for both. The proof for *n* = 4 printed in the note is BeiningWu's.
- The reduction of the conjecture to the weighted switching inequality H2 is due to Cameron-Lyons, with conditional Lean code (note 2918993). Note 2919008 also shows that H2 cannot be proved one power of *t* at a time: the coefficientwise version fails for two rings of three rows at *d* = 1. H2 itself is open.
- The ring is Example 17 of Cames van Batenburg, Haxell, Kang and Wdowinski, [arXiv:2611.21966](https://arxiv.org/abs/2611.21966).
- The example in `PinExample.lean` was described earlier by hjamet (note 2885512); the Lean proof is ours.
- One AI agent carried out the literature audit, and another an independent audit of the degree-two proof.
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5, Opus 5.6) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed.

Code is licensed under Apache-2.0 (`LICENSE`); the paper, figure and prose under CC BY 4.0 (`NOTICE`).
