# All projection bounds for a star of rows

Sinity · 27 December 2026 · Written proof

Suppose rows have total mass two, each label forbids total mass at most one, and every conflict joins a fixed central row to one of the other rows. There is a single law on independent transversals satisfying (14) of [Minimizing agreements between independent transversals](../paper/energy-transversals.pdf) for **every** nonempty projection. It therefore satisfies the energy comparison for all nonnegative row parameters. Disjoint unions and balanced splits preserve the conclusion by Theorem 3 there.

Use probability measures, dividing every row mass by two. Write $\alpha$ for the central measure and $\beta_i$ for the leaves. For an $r$-row marginal, (14) says precisely that the mean square of its density against the product probability measure is at most $2^{r-1}$.

## One leaf

First omit the leaf index. Write $u(x)$ for the $\beta$-mass forbidden by a central label $x$, $s(x)=1-u(x)$, and $t(y)$ for the $\alpha$-mass compatible with $y$. Both $s$ and $t$ are at least $1/2$. Integrals over forbidden or compatible labels use the measure of the opposite row.

We use the coupling from the proof of [Counting independent transversals at twice the maximum degree](https://hexagonmath.org/2612.05701), Theorem 5.3. It gives nonnegative functions $a,b$ of mean one and a constant $c\ge0$ such that

$$
a(x)=c+\frac{\int_{\rm forbidden} b(y)\,d\beta(y)}{s(x)},\qquad
b(y)=c+\frac{\int_{\rm forbidden} a(x)\,d\alpha(x)}{t(y)}.
$$

The coupling density $f$ is $a(x)+b(y)-c$ on compatible pairs and zero otherwise. The two displayed equations give row and column means one, so $\int f^2=\int f(a+b-c)=2-c$.

Put $h=a-c$. Since $a\ge c$ and $\int a=1$, the numerator in the equation for $b$ is at most $1-ct$, hence $0\le b\le1/t\le2$. Integrating that same equation and using $1/t\le2$ gives $1-c\le2\int au\,d\alpha$. Consequently, with $\bar u=\int u\,d\alpha$,

$$
\int h(1-2u)\,d\alpha\le2c\bar u. \tag{1}
$$

Let $B=\int b^2\,d\beta\ge1$ and $R(x)=\int f(x,y)^2\,d\beta(y)$. The excess $\delta=R-B$ satisfies

$$
\delta=2h-sh^2-\int_{\rm forbidden}b^2\,d\beta,\qquad
0\le\delta\le\min(2h,u/s).
$$

Indeed the forbidden integral of $b$ is $sh\le2u$. Its second moment is at most $2sh$, giving $\delta\ge h(2u-sh)\ge0$. If $u>0$ the second moment is at least $s^2 h^2/u$, giving $\delta\le 2h-sh^2/u\le u/s$. At $u=0$ we have $h=\delta=0$.

Thus $R=B(1+z)$ for $z=\delta/B$ with

$$
0\le z\le 2u,\qquad
\int z\,d\alpha=\frac{2-c-B}{B},\qquad
\int z(1-2u)\,d\alpha\le\frac{4c\bar u}{B}. \tag{2}
$$

## Several leaves

Draw the centre from $\alpha$ and, conditionally on it, draw leaves independently by the conditional densities $f_i(x,\cdot)$. This law is supported on independent transversals. Take any $m$ leaves, indexed in order of decreasing $\bar u_i$. The total load condition gives $\sum_i u_i(x)\le1/2$, so $\bar u_i\le1/(2i)$.

We claim $\int\prod_{i=1}^m R_i\,d\alpha\le 2^m$. To see this, expand

$$
\prod_i(1+z_i)=1+\sum_i z_i+\sum_{i=2}^m z_i\left(\prod_{j<i}(1+z_j)-1\right).
$$

Write $v=\sum_{j<i}z_j\le1-2u_i$. For $i=2$ the parenthesis equals $v$. For $i=3$ it is at most $v+v^2/4\le 5v/4$. For $i\ge4$ it is at most $e^v-1\le(e-1)v\le2v$. In every case it is at most $(i/2)(1-2u_i)$. By (2) its product with $z_i$ has integral at most $2i c_i\bar u_i/B_i\le c_i/B_i$. It follows that

$$
\int\prod_i(1+z_i)\,d\alpha\le 1+\sum_i\frac{2-B_i}{B_i}
\le\prod_i\frac{2}{B_i},
$$

where $B_i\le 2-c_i$ by (2). This proves the claim. Its left side before dividing out the $B_i$ is exactly the required mean square for the centre and those $m$ leaves.

Finally suppose the centre is omitted, with $m\ge1$ leaves recorded. Define

$$
H_i(x,x')=\int f_i(x,y) f_i(x',y)\,d\beta_i(y).
$$

The required mean square is $\int\prod_i H_i\,d(\alpha\times\alpha)$ by expansion. Each $H_i$ is itself a coupling density with marginals $\alpha$, and $H_i(x,x')\le\sqrt{R_i(x)R_i(x')}$. Keep $H_1$ as the sampling density and use the square-root bound on the others. Cauchy–Schwarz under this coupling gives an upper bound of $\int\prod_{i=2}^m R_i\,d\alpha\le2^{m-1}$, as desired. This includes a single leaf by the empty product convention.

## Attaching more rows

A new leaf can be added to **any** system with a law satisfying (14) if its link to its parent admits a compatible coupling of their prescribed marginals with

$$
\int f(x,y)^2\,d\beta(y)\le2\qquad\text{for every parent label }x.
$$

Here $\alpha,\beta$ are the parent and leaf probability measures. The old parent marginal equals $\alpha$ by the singleton condition and equality in Cauchy–Schwarz. Keep the old law and draw the new label from the indicated conditional density. Given any nonempty collection of old recorded labels, the conditional density of the new one is a mixture of these densities, so its mean square is at most two by convexity. Recording that label thus multiplies the old projected mean square by at most two. Recording just the new label gives its prescribed marginal.

One sufficient condition is $f\le2$. Such a coupling exists whenever **each label on both sides forbids probability at most $\ell=\sqrt2-1$ on this link**. To see this, give the source edges capacities $\alpha(x)$, compatible edges capacities $2\alpha(x)\beta(y)$ and sink edges capacities $\beta(y)$. By max-flow min-cut it suffices that every rectangle $A\times B$ contains compatible pairs of product measure at least $(a+b-1)/2$, where $a=\alpha(A)$ and $b=\beta(B)$. Interchange sides to have $a\le b$. Twice the measure in question is at least $2a(b-\ell)$. The difference

$$
2a(b-\ell)-(a+b-1)
$$

is minimized over $a\le b\le1$ at $b=1$ for $a\le1/2$, giving $(1-2\ell)a\ge0$, and at $b=a$ otherwise, giving $2(a-1/\sqrt2)^2\ge0$.

This threshold for guaranteeing a coupling with $f\le2$ is sharp. For any larger load bound, choose a rational $l$ strictly between $\ell$ and that bound with $l<1/2$, then rational $a$ sufficiently close to $1/\sqrt2$ that $2a(a-l)<2a-1$. Use two uniform rows of the same size $N$ clearing both denominators. In a rectangle with $aN$ labels on each side put $lN$ disjoint perfect matchings of conflicts, possible by cyclic shifts. There are no other conflicts. The rectangle fails the cut test. This obstruction concerns the pointwise density cap alone.

In particular the star result extends to arbitrary trees attached to the star one leaf at a time under this link condition.

This is a written proof. Its two-row input is the explicit construction in the proof of Theorem 5.3. The mean-square bound of that theorem alone would not give (1) and (2).

AI assistants developed and checked this argument under Sinity's direction. No independent human review is claimed. See also the [forest extension](Forests.md), the [two endpoint bounds](Endpoints.md) for merge trees and the [formal results on the projection test](README.md). CC BY 4.0.
