# The weighted switching inequality H2 is false, in Lean

Cameron-Lyons reduced the counting conjecture (at least 2*d*<sup>*n*</sup> independent transversals) to an inequality between weighted counts of switches. science-prince published a reduction in Lean with this inequality as the hypothesis `H2` ([pull request #330665](https://github.com/lefttosolve2/open-math-agents/pull/330665) of open-math-agents). This project proves that `H2` is false. So is the weaker inequality through which the reduction uses it. The conjecture itself is not affected.

The folder is a Lean project of its own, for Lean and Mathlib 4.37.1. The [main page](../README.md) of the repository has the papers on the conjecture.

| Lean name | Statement |
|---|---|
| `OMA.NotH2.not_H2` | `H2` is false. |
| `OMA.NotH2.not_secondCondition` | The weaker inequality is false: for 0 < *t* < 1 the sum over all choices of (*K*(*K* − 1) − *t*<sup>2</sup>(*n* − *K*)(*n* − *K* − 1)) *t*<sup>*K*</sup> is at most 0. Here *K* is twice the number of conflicts of the choice. |
| `not_H2_original` | The same as `not_H2`, for the definition in the published file. |
| `H2_same`, `second_same` | The two statements in `NotH2.lean` agree with those of the published file. |

## The example

The graph has 3953 rows of 32 labels, and every label has at most *d* = 16 neighbours. In a chain of 2001 rows, each row has two halves, and the second half of a row is joined completely to the first half of the next. Hubs hang at both ends: 16 further rows at each free half, and each of these carries two chains of 30 rows. A choice without conflict must use a free half at one end or at both, and there every hub costs a factor of at least 2. With one conflict a choice can avoid both free halves. So the choices with exactly one conflict are more than *n*(*n* − 1)/2 times as many as those without. For small *t* both inequalities exclude this.

A smaller example, with 975 rows and *d* = 5, is checked by a program in [`computations/weighted-switches`](../computations/weighted-switches/), not in Lean. For small *t* it violates H2, but not the weaker inequality.

## Files

- `NotH2.lean` has the proof.
- `Compare.lean` compares its statements with the published ones and prints the axioms.
- `OMAStatements/` and `OMAReductions/` contain one file each from [open-math-agents](https://github.com/lefttosolve2/open-math-agents), commit `bdddf435f54568627d7737f53fabe1b240dd3ca7`: `statements/independent-transversals-count-at-twice-maximum-degree.lean` and `reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean`. They were written for Lean 4.33.1. Here they have a module header and public imports, so that they compile with Lean 4.37.1 as modules; the statements and proofs are unchanged. They are licensed under Apache-2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors. The reduction is by science-prince.

The statement file contains the open conjecture, `main`, with `sorry` as a placeholder. Lean therefore prints a warning. The theorems here do not use it: the axiom report has only `propext`, `Classical.choice` and `Quot.sound`, and not `sorryAx`.

## Checking it

    lake exe cache get
    lake build

With Mathlib already built, the whole build takes about two minutes and 3.6 GB of memory here; most of it goes into the published reduction, which imports all of Mathlib. `lake build NotH2` checks the proof alone.

The proofs are checked by Lean's own kernel. The outside checkers have not been run on them. The proofs were written by AI agents, and no person has reviewed them.

Licence: Apache-2.0, see [NOTICE](../NOTICE).
