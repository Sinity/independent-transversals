# One law for cacti and for blocks with thin links

Lean 4 proofs of cases C and D of Theorem 1.1 of [*One law for every projection of an independent transversal*](../paper/one-law.pdf). Case A, forests, is in [`lean-forest-law`](../lean-forest-law/).

Every row has 2*d* labels, and every label has at most *d* conflicts in other rows. A law on the choices without conflict is *good* if two independent draws agree on every nonempty set *S* of rows with probability at most 1/(2*d*<sup>|*S*|</sup>). Such a law gives at least 2*d*<sup>*n*</sup> choices for *n* rows.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 C: *d* = 2 and the graph of rows is a cactus | `Cactus.cactus_good` in [CacFinal](cactus/CacFinal.lean) | complete. A cactus is a graph in which two cycles with a common edge have the same edges |
| Theorem 6.1, on attaching cacti and on smallest exceptions | `Cactus.cactus_strong`, `attach_cactus`, `minimal_structure`, `minimal_blocks`, `few_rows` | complete. The kernel evaluates the finite part |
| Theorem 1.1 D: blocks of at most *k* rows with forests inside, and at most *δ*<sub>*k*</sub>*d* conflicts of a label with any row outside its block | `Thick.thickForestLaw` in [Process](blocks/Process.lean) | complete, for every partition into blocks and every *d* ≥ 1. It says something only for *d* ≥ 1/*δ*<sub>*k*</sub>, and *δ*<sub>*k*</sub> is extremely small |
| Theorem 7.1, prescribed laws on the blocks | `Thick.processLaw_marginals`, `Thick.processLaw` | for the weights *G* and the constant 0.6935. The general form is a written proof |

**Written proofs, not in Lean:** case B, Theorem 4.1, attaching systems (Section 5), the general Theorem 7.1, Section 8 and the appendix. For case B, Lean has the [splitting lemma](../lean-energy/ProjectionSplit/).

## Reproduce

`PROJECT` is a Lake project with Lean 4.37.1 and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, already built. The page of [`lean-forest-law`](../lean-forest-law/) shows how to make one.

```sh
bash lean-one-law/check.sh PROJECT            # all 115 modules, about 25 minutes on one core
JOBS=4 bash lean-one-law/check.sh PROJECT cactus   # one part: forest, blocks or cactus
```

The script compiles everything in a new directory and fails if a file contains `sorry`, `native_decide` or an added axiom, or if an axiom report names anything except `propext`, `Classical.choice` and `Quot.sound`. It takes the eleven modules of the forest part from `lean-forest-law/lean`.

## Review

AI systems wrote the proofs under Sinity's direction. A separate AI session of the same model family compiled all 115 modules and compared the main statements with the paper. The eleven forest modules lay beside the others then, with the same code and partly other comments. The script was adjusted to the present folders after that. A second kernel has checked the forest part only. There was no human review.

Licence: see [NOTICE](../NOTICE).
