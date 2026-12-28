# One law for weighted row forests

Lean 4 proof of case A of Theorem 1.1 of [*One law for every projection of an independent transversal*](../paper/one-law.pdf). Every row has its own finite label set with probabilities ν. Labels of different rows may conflict, every label has load at most 1/2, and the graph on the rows is a forest. Then **one** probability law on the choices without conflict has the marginals ν and satisfies, for every nonempty set *S* of rows,

$$\sum_x \frac{P_S(x)^2}{\nu_S(x)}\ \le\ 2^{|S|-1}.$$

| Declaration | Statement |
|---|---|
| `Audit.stitch_theorem` in [Audit](lean/Audit.lean) | the theorem above, in the terms of Mathlib, with masses μ = 2ν |
| `Thick.mass_law` in [Main](lean/Main.lean) | the same for one common label type, zero masses allowed |
| `Thick.forest_law` | rows of 2*d* equal labels and at most *d* conflicts for each label, *d* ≥ 1 |
| `Thick.card_transversals`, `Thick.card_restrictions` | at least 2*d*<sup>*n*</sup> choices without conflict for *n* ≥ 1 rows, and 2*d*<sup>\|*S*\|</sup> restrictions to *S*. The number 2*d*<sup>*n*</sup> for forests was known. New is one law for all *S* |

## Not proved here

- **Blocks of rows.** `Thick.thick_of_process` in [Target](lean/Target.lean) derives a statement on blocks with thin links from another one, `ProcessLaw`. In this folder `ProcessLaw` is a hypothesis. [`lean-one-law`](../lean-one-law/) proves it, and with it the theorem on blocks.
- The theorem first appeared as Theorem 1 of [*Projection laws on weighted row forests*](../paper/forest-laws.pdf), with another proof. The lemmas of that paper and its polynomial inequality (8) keep their written proof with an [exact check](../computations/forest-laws/). The comments in the Lean files use the numbers of that paper.
- That the law is the tree law of the earlier paper, and the consequence for generating functions with all *t*<sub>*i*</sub> ≥ 0, are written proofs.

## Reproduce

In this folder, with `W` a new directory outside the repository:

```sh
W=$(mktemp -d); mkdir $W/proj; cp project/* $W/proj/
(cd $W/proj && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update && lake exe cache get)
cmp project/lake-manifest.json $W/proj/lake-manifest.json
KEEP=$W/dir bash replay.sh $W/proj          # ten modules, fresh objects
bash check2.sh $W/proj "$(cat $W/dir)"      # statements, axioms, two kernel checkers
```

Lean and Mathlib are pinned at 4.37.1. All 403 constants use only `propext`, `Classical.choice` and `Quot.sound`. Lean's `leanchecker` and the independent kernel NanoDa accepted the theorems.

## Review

AI systems wrote the proofs under Sinity's direction. A separate AI session of the same model family replayed the ten modules from source and derived its own statement of the theorem from `Audit.stitch_theorem`. The text of comments was edited after that, the code was not. There was no human review.

Licence: see [NOTICE](../NOTICE).
