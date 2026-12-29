# Parity blocks in Lean

These files belong to Appendix A of [*The ring minimizes weighted sums*](../paper/ring-sums.pdf), *What do link deletions determine?* Its examples use blocks in which each row chooses one bit for every link at this row, with a given parity. Two labels conflict on a link if their bits agree there.

| Declaration | What it proves |
| --- | --- |
| `Fiber29.directFibre` in [`Direct.lean`](Direct.lean) | For *n* rows and *m* links, a prescribed word of agreements and disagreements comes from 2<sup>*m*−*n*+1</sup> choices of bits if its parity fits, and from none otherwise |
| `Fiber29.projection` in the same file | If at least one link is left free, the number of choices does not depend on the prescribed parities of the rows |
| `Fiber29.directGap` in the same file | The difference of the sums for two blocks, one of even and one of odd total parity, for *c* colours and any integer strength. It is zero as soon as one link is deleted |
| `Fiber29.normalized` in [`Colour.lean`](Colour.lean) | The same difference in units of mass, with denominators cleared, for at least one link |

**Lean proves these steps and not the theorems of the appendix.** The graph is given as a sequence of added vertices and links, and every connected graph has such a sequence. That fact, the passage to weighted rows with load at most one, and Theorems A.1 to A.3 have written proofs only. So does Section A.5.

A separate AI session rebuilt the files with Lean 4.37.1, checked what the statements mean and counted small cases with a program of its own. The theorems use at most the axioms `propext`, `Classical.choice` and `Quot.sound`. There was no human review.

`bash check.sh` compiles everything from empty objects, without Mathlib.

AI systems wrote the formal proof under Sinity's direction. Code is under Apache 2.0, text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
