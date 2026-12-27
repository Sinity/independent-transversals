# Projection bounds on forests, including maximum degree two

Sinity · 27 December 2026 · Written proof

Use positive label masses summing to two on each finite row, as in [All projection bounds for a star of rows](Stars.md). Divide masses by two to make each row a probability space. Each label forbids total probability at most $1/2$ across all other rows. A link joins two rows with at least one conflict. Assume that the links form a forest. In this normalization the bound (14) on a nonempty projection onto $m$ rows says that its density relative to the product probability measure has mean square at most $2^{m-1}$.

**Theorem.** When every row has four equally likely labels and every label has at most two conflicts, there is a law on independent transversals satisfying (14) of [Minimizing agreements between independent transversals](../paper/energy-transversals.pdf) on every nonempty projection. Hence the same law satisfies the energy comparison for all nonnegative row parameters.

The following more general condition suffices. For each link, consider two possible properties.

1. The two row measures admit a coupling on compatible pairs with density at most two against their product.
2. There are subsets $A,B$ of the two rows, each of probability $r\ge1/2$, such that every label in either subset forbids probability exactly $1/2$ inside the other subset.

The conclusion holds if at most one link per component has neither property.

## A cut criterion

Let $\alpha,\beta$ be the two row measures. Property 1 holds if and only if for every pair of subsets of probabilities $a,b$ the product measure of the compatible pairs between them is at least $(a+b-1)/2$. Indeed, give the edges from the source and to the sink the respective label probabilities as capacities. Give each compatible pair capacity twice its product probability. The condition says exactly that every cut has capacity at least one. Apply the finite max-flow min-cut theorem.

In particular property 1 holds whenever the total product measure of the conflicts on the link is at most $1/4$. To see this suppose $a\le b$. If $a\le1/2$ the forbidden measure in the rectangle is at most $a/2$, and

$$
ab-a/2-(a+b-1)/2=(1/2-a)(1-b)\ge0.
$$

If $a\ge1/2$ then $ab-1/4-(a+b-1)/2=(a-1/2)(b-1/2)\ge0$. The incident forbidden measures at any row sum to at most $1/2$. Consequently the links failing property 1 form a matching. This already gives the result for at most one link of forbidden measure above $1/4$ per component, in particular for stars.

The $1/4$ threshold for guaranteeing property 1 alone is sharp. On two equal uniform rows take subsets of the same rational probability $a=1/2+\varepsilon<1$ and put a regular graph of conflicts inside their rectangle, with every label there forbidding probability $1/2$. This is possible by cyclic shifts after clearing denominators. With no other conflicts, the total forbidden measure is $1/4+\varepsilon/2$, yet the compatible measure in the rectangle is $a\varepsilon<\varepsilon$. These examples satisfy property 2.

For four equally likely labels a failed cut needs both subsets to have size three. Indeed both probabilities exceed $1/2$, and a full row always satisfies the cut by the load bound. In the $3$ by $3$ rectangle a failure requires more than five forbidden pairs. Six is the maximum, so each label there forbids exactly two in the opposite subset. This gives property 2 with $r=3/4$.

## Adding a pair of rows

For a link with property 2 write $x,y$ for the two labels, in rows $X,Y$. Saturation means that labels in $A,B$ have no other conflicts. On compatible pairs put

$$
f(x,y)=\frac{\mathbf 1_A(x)+\mathbf 1_B(y)}r,
$$

and set $f=0$ on conflicts. Each row and column of this density has mean one. For example, on $A$ the integral is $(2(r-1/2)+1-r)/r=1$, and off $A$ it is $r/r=1$. Its conditional mean square is

$$
R(x)=\int f(x,y)^2\,d\beta(y)=
\begin{cases}(3r-1)/r^2&x\in A,\\1/r&x\notin A.\end{cases}
$$

Thus $\int R\,d\alpha=2$, as required by (14) on the pair.

Suppose the pair is attached to an existing system by one link from $X$ to a parent row of law $\pi$. We construct a coupling density $g(p,x)$ against $\pi\times\alpha$ on that link. For $x\notin A$ take $p$ distributed according to $\pi$ conditioned on compatibility with $x$, so $g(p,x)\le2$. Put

$$
u(p)=\int_{x\notin A}g(p,x)\,d\alpha(x).
$$

We have $0\le u(p)\le2(1-r)\le1$ and $\int u\,d\pi=1-r$. For $x\in A$ set $g(p,x)=(1-u(p))/r$. These labels are compatible with all parents. Both marginals are correct and $g\le2$ everywhere.

Given the parent label $p$, use density $g(p,x)f(x,y)$ for the new pair. Writing $u=u(p)$, the conditional mean square on both new rows satisfies

$$
\int g(p,x)^2R(x)\,d\alpha(x)
\le \frac{2u}r + \frac{(3r-1)(1-u)^2}{r^3}\le4.
$$

The first inequality uses $g^2\le2g$ off $A$. For the second, the right side is convex in $u\in[0,1]$. At one use $2/r\le4$ and at zero use $4r^3-3r+1=(2r-1)^2(r+1)\ge0$. For just one new row the conditional density is at most two, by the bound on $g$ and the column means of $f$. Its mean square is therefore at most two.

These estimates preserve all projection bounds. Indeed for any nonempty set of old recorded rows, condition on their values. The conditional law on the recorded new rows is a mixture over the parent label, so its mean square is at most $2^j$ for $j$ recorded new rows by convexity. Multiplying by the squared old marginal density and integrating gives the bound $2^{m+j-1}$ for $m\ge1$ old rows. With no old row recorded, the new pair has density $f$ since the parent has law $\pi$, so all bounds still hold. Every individual row retains its prescribed marginal.

**A more general attachment test.** The proof only needs a compatible pair coupling $f$ of mean square at most two and a set $H$ of $X$-labels compatible with every parent label, with $p_0=\alpha(H)\ge1/2$, such that

$$
\int_H R\,d\alpha\le4p_0^2,\qquad R(x)\le2\quad(x\notin H).
$$

Use the same construction for $g$ with $H$ replacing $A$. The contribution from outside $H$ is at most $4u$, and the contribution from $H$ is at most $4(1-u)^2$. Their sum is at most four. The proof for a single new row is unchanged. This test can be applied in the orientation in which the new pair is attached.

## Assembly

Contract the links failing property 1. They are disjoint, and the contracted graph is still a forest. In each component, root at the contracted link with neither property if there is one, and otherwise anywhere. For an initial pair use the coupling of mean square at most two from [Counting independent transversals at twice the maximum degree](https://hexagonmath.org/2612.05701), Theorem 5.3. An initial single row has its prescribed law. Proceed from the root outwards. A single new row attaches by property 1 and the leaf argument in [Stars.md](Stars.md). A new contracted pair has property 2 and attaches by the construction above, naming its row incident to the parent $X$. There is just one link to the earlier rows. Take independent laws across different components. For a projection meeting $k$ components in a total of $m$ rows the mean squares multiply to at most $2^{m-k}$. This proves the theorem.

In the notation of [Stars.md](Stars.md), the case $c=0$ of the explicit two-row construction always gives property 2. Indeed $1-c\le2\int au$ and its analogue on the other side show that every label with $a>0$ or $b>0$ is saturated. The equations for $a,b$ show that a forbidden neighbour of a positive label is positive. Thus $A=\{a>0\}$ and $B=\{b>0\}$ have all their conflicts inside the two subsets, and their probabilities agree by counting the conflicts from both sides.

AI assistants developed and checked the argument under Sinity's direction. No independent human review is claimed. Text licensed under CC BY 4.0.
