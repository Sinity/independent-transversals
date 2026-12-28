# Least agreement energy

The paper that this supplement belongs to is now part of [*Independent transversals with few agreements*](../paper/few-agreements.pdf). The numbers below are those of the earlier paper.

Sinity · 27 December 2026

This supplement to [*Minimizing agreements between independent transversals*](../paper/energy-transversals.pdf) formalizes the optimization and projection arguments in Sections 6 and 7. It also proves a converse for a single distribution. All declarations are in the namespace `Agreement` in [Dual.lean](Dual.lean).

A state in the finite set $X$ records a word $w(x)$. The application takes $X$ to be the independent transversals and $J$ to be all rows. A law $p$ on $X$ assigns nonnegative real weights summing to one. The kernel multiplies a factor $1+t_i$ on each recorded row where two words agree. In Section 6 each increment $t_i$ equals $dt$.

For [stars of rows](Stars.md) and [forests at degree two or under a condition on the links](Forests.md), one law works for all nonnegative parameters. The accompanying [note on small and large parameters](Endpoints.md) proves the comparison near both ends of the range for systems admitting certain two-row merges, including forests.

## What the proof gives

- `expansion` and `collision_sq` prove (12) with arbitrary row increments. The matrix is positive semidefinite for nonnegative increments. It is positive definite if the recorded words distinguish the states and every increment is positive.
- `exists_optimal` gives a minimizing law whenever $X$ is nonempty. `exists_unique_optimal` proves uniqueness under the strict hypotheses above. `zero_boundary` gives energy one for every law at zero.
- `potential_of_optimal`, `optimal_of_potential` and `support_equality` give the necessary and sufficient optimality test. For a law $q$, every coordinate of $Kq$ must be at least $q^T Kq$, with equality on its support.
- `certified_lower` gives a division-free bound. `duality` proves that the least energy is the **greatest** value of $m^2/(q^T Kq)$ over laws $q$ and $0\le m\le\min_x (Kq)_x$. This maximum is attained even when some increments vanish.
- `diagonal` and `count_of_envelope` prove the implication from (13) to $|X|\ge 2d^n$ for $n=|J|>0$. It suffices to find a law at each $t\ge1$. The law may depend on $t$. The proof uses a finite choice of $t$ under the contrary assumption.
- `projection_envelope` covers labels of equal mass within each row. `split_contraction` proves the weighted inequality for one recorded half of a balanced split, conditional on the other recorded coordinates.

## A finite test for every row parameter

Let $a_i(y)=1/\mu_i(y)$ and give a match at label $y$ in row $i$ the factor $1+a_i(y)t_i$. Theorems `weighted_collision_sq` and `weighted_expansion` compute the coefficients of the energy for independent samples from $p$. For **one fixed law** $p$, `simultaneous_iff` proves the equivalence

$$
\mathbb E\prod_{i\in J}\left(1+\frac{t_i}{\mu_i(X_i)}\mathbf 1_{X_i=Y_i}\right)
\le \frac{1+\prod_{i\in J}(1+t_i)}2\quad\text{for all }t_i\ge0
$$

if and only if

$$
\sum_x \frac{p_S(x)^2}{\prod_{i\in S}\mu_i(x_i)}\le\frac12
\quad\text{for each nonempty }S\subseteq J.
$$

For necessity, set all parameters outside $S$ to zero and those in $S$ to a common large value. A violation on $S$ forces the leading term alone to exceed the proposed bound. The Lean proof gives an explicit finite value. The distinction between a fixed law and the parameter-dependent law in `count_of_envelope` is essential to this test.

[*One law for every projection of an independent transversal*](../paper/one-law.pdf) proves existence in four cases, for example when each label has neighbours in at most one other row. [ProjectionSplit](ProjectionSplit/) checks just the two-row lemma in the construction for that case. Section 4 of [*Pointwise bounds for random independent transversals*](../paper/pointwise.pdf) treats a separate sampling rule for rows of four labels.

The general existence of such laws and the conjectural count remain open. The graph constructions in Theorem 3 and the switching and integration arguments for the bound $(d/6.455)^n$ are outside this supplement. See the [exact computations](../computations/energy-transversals/) for the numerical checks in the paper.

## Can a single law pass the test?

There is an exact alternative. This part has a written proof. Suppose $X$ and $J$ are nonempty. For each nonempty subset $S$ of $J$, let $K_S$ be the matrix whose entry at $x,y$ is zero if their projections differ, and $1/\mu_S(x_S)$ otherwise. Write $C_S(p)=p^T K_Sp$. For a probability vector $\lambda$ on these subsets put $K_\lambda=\sum_S\lambda_S K_S$. Then

$$
\min_p\max_S C_S(p)
=\max_{\lambda,q}\left(2\min_{x\in X}(K_\lambda q)_x - q^T K_\lambda q\right).
$$

Both $p$ and $q$ range over all laws on $X$. In particular, a pair $\lambda,q$ with right-hand value greater than $1/2$ certifies that **no single law** satisfies (14). If (14) is impossible, such a certificate exists. For rational label masses it can be checked in rational arithmetic, since a strict inequality persists under sufficiently small rational perturbations within the two simplices. This test leaves open whether a different law for each scalar parameter can meet (13).

**Proof.** Each projection matrix is positive semidefinite by the sum of squares formula. Apply this to $p-q$ and average with weights $\lambda$. This gives

$$
\max_S C_S(p)\ge p^T K_\lambda p
\ge 2p^T K_\lambda q-q^T K_\lambda q
\ge 2\min_x (K_\lambda q)_x-q^T K_\lambda q.
$$

Conversely, fix any $b$ strictly below the left-hand minimum. Choose $q$ minimizing $\sum_S(C_S(q)-b)_+^2$ on the simplex. Take $\lambda_S$ proportional to $(C_S(q)-b)_+$. Their sum before normalization is positive by the choice of $b$. The derivative towards each point mass is nonnegative. Since $u\mapsto(u_+)^2$ has derivative $2u_+$ even at zero, division by four times that sum gives

$$
(K_\lambda q)_x\ge q^T K_\lambda q\quad(x\in X).
$$

Equality holds at the minimum over $x$ by averaging against $q$. Hence the value certified by this pair is $q^T K_\lambda q=\sum_S\lambda_S C_S(q)>b$. This holds for every such $b$. Compactness and continuity give attainment on both sides.

## Checking the proofs

Use Lean 4.37.1 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). From this directory, with Elan, Bash and Python 3 available, run

```sh
lake exe cache get
bash check.sh
```

The script compiles a fresh copy of the source and checks that every public theorem has an axiom report using only `propext`, `Classical.choice` and `Quot.sound`. For use from another Lean file, run `lake build` and `import Dual`.

AI assistants wrote and checked the proofs under Sinity's direction. Code is licensed under Apache 2.0 and prose under CC BY 4.0. See [NOTICE](../NOTICE).
