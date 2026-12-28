# Independent choices with load one half, in Lean

`HalfLoad.lean` proves the main results of [*Independent choices with load one half*](../paper/half-load.pdf) with the constant 9.42. It joins the count (*d*/4.71)<sup>*n*</sup> from [`lean-helper-bounds`](../lean-helper-bounds/) with the passage from counts to probabilities in [`lean-local-lemma`](../lean-local-lemma/).

| Paper | Declaration | Statement |
| --- | --- | --- |
| Theorem 1.1 | `HalfLoad.local_lemma` | Independent random variables with values in any spaces and measurable conflicts. If almost every value of each variable has load at most 1/2, there is no conflict with probability at least 9.42<sup>−*n*</sup> |
| Section 5 | `HalfLoad.uniform_choices`, `listColourings` | the same for finite sets and for lists of any sizes |
| Theorem 5.1 | `HalfLoad.listColourings_uniform` | at least (*d*/4.71)<sup>*n*</sup> colourings from lists of 2*d* colours. The strict inequality in the paper is a written step |
| Theorem 5.2 | `HalfLoad.rainbowMatchings_uniform` | at least (2(*D* − 1)/4.71)<sup>*n*</sup> rainbow matchings |

Section 11 of the paper lists the other theorems in Lean and their folders. Proposition 2.2, Theorem 6.1, Corollary 6.2, part B of Theorem 7.1 and Proposition 8.1 are written proofs. In part A of Theorem 7.1 Lean starts from inequalities that are derived on paper.

## Reproduce

`PROJECT` is a Lake project with Lean 4.37.1 and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, already built. Run this in the main folder of the repository:

```sh
bash lean-half-load/check.sh PROJECT .            # about ten minutes on one core
JOBS=4 bash lean-half-load/check.sh PROJECT .     # four modules at a time
```

The script compiles `HalfLoad.lean` and all modules of this repository that it imports. It fails if one of them contains `sorry`, `native_decide` or an added axiom, or if one of the five axiom reports names anything except `propext`, `Classical.choice` and `Quot.sound`.

AI systems wrote the proof under Sinity's direction. A separate AI session of the same model family compiled `HalfLoad.lean` with its 109 imported modules and compared the statements with the paper. There was no human review.

Licence: see [NOTICE](../NOTICE).
