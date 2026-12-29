# Agreement energies at small and large parameters

Sinity · 27 December 2026 · Written proof

Can the same distribution on independent transversals control agreements when some rows receive much more weight than others? For systems obtained by the two-row construction below, including every forest of rows, we prove the comparison with the ring at both ends of the parameter range. The distributions for the two ends can differ. The comparison at intermediate parameters remains open in general. For [forests at maximum degree two and some other forests](Forests.md), it holds throughout.

This is a supplement to [*Minimizing agreements between independent transversals*](../paper/energy-transversals.pdf), Sections 6 and 7. We use the coupling theorem from [*A weighted counting conjecture for independent transversals*](../paper/weighted-counts.pdf), Theorem 3.1 (Theorem 5.3 in [version 13 of the counting paper](../paper/independent-transversals-v13.pdf)), proved in Lean as `DenseLinks.two_rows`. Our extra step is to choose a coupling of least squared density at each merge and examine which projected pairs can attain equality together.

## Construction and result

Each of the $n\ge1$ rows has finitely many labels of positive masses $\mu_i$ summing to two. Write $\nu_i=\mu_i/2$. A word chooses one label in each row. It is legal if it contains no conflicting pair. For a law $P$ on legal words, write $P_S$ for its marginal on rows $S$ and $\mu_S$ for the product of their mass measures. Put

$$
 C_S(P)=\sum_x P_S(x)^2/\mu_S(x).
$$

For two independent draws $X,Y$ from $P$ the desired comparison is

$$
 \mathbb E\prod_{i=1}^n\left(1+\frac{t_i}{\mu_i(X_i)}\mathbf 1_{X_i=Y_i}\right)
 \le \frac{1+\prod_{i=1}^n(1+t_i)}2. \tag{1}
$$

The left side less the right side is exactly

$$
 \sum_{\varnothing\ne S\subseteq [n]}(C_S(P)-1/2)\prod_{i\in S}t_i. \tag{2}
$$

Take a full binary tree with the rows as leaves, starting each leaf with law $\nu_i$. At an internal node let $\alpha,\beta$ be the two child laws, restricted to their positive supports. A pair of child words is compatible if there is no conflict between them. Require **each word to be compatible with at least half the probability mass of the opposite child**, in both directions. Among the couplings on compatible pairs with marginals $\alpha,\beta$ choose one minimizing $\mathbb E_{\alpha\times\beta}f^2$, where $f$ is its density relative to $\alpha\times\beta$. The cited theorem and compactness give a minimum at most two. This constructs a new law while preserving every descendant marginal.

Assume that the construction can be performed all the way to the root and let $P$ be its law. For instance, suppose each label forbids total mass at most one, and joining rows that have conflicts gives a forest. Merge connected pieces across a single edge, then merge the components. Each test of compatibility across an edge uses just the two original row marginals, so the half-mass requirement holds.

**Proposition.**

1. $C_{\{i\}}(P)=1/2$ and $C_{\{i,j\}}(P)\le1/2$. If every pair in a set $S$ of size at least two attains equality, then $C_S(P)=1/2$.
2. There is a $\delta>0$ such that $P$ satisfies (1) whenever $0\le t_i\le\delta$ for all $i$. If $n\ge3$ and all these parameters are positive, the inequality is strict unless the labels can be partitioned into two independent sets each of mass one in every row.
3. For some finite $T>0$, one law satisfies (1) whenever all $t_i\ge T$. If the total product mass $Z$ of legal words under $\prod_i\mu_i$ equals two, then $P_S(x)\le\mu_S(x)/2$ for every nonempty $S$ and every $x$. In this case $P$ works for all nonnegative parameters.

## Equality on a set of pairs

The singleton assertion follows from the marginals. Take the least common ancestor of two distinct leaves $i,j$. Projecting its density $f$ to those labels amounts to taking the conditional expectation under $\alpha\times\beta$. The projected density is relative to $\nu_i\times\nu_j$, so

$$
 4 C_{\{i,j\}}(P)\le\mathbb E_{\alpha\times\beta} f^2\le2.
$$

If the pair is tight, both inequalities are equalities. The density then depends only on the two labels, everywhere on the product of the child supports.

Suppose $|S|\ge3$ and all its pairs are tight. At the least common ancestor of $S$, write $A,B$ for the selected leaves in the respective children, with $|A|\ge2$ after interchanging them if necessary. For each child word $x$ on the first side, consider the whole function $y\mapsto f(x,y)$. This function is determined by each label $x_i$, $i\in A$, separately. It takes more than one value as $x$ varies, since otherwise the column means of one would force $f=1$, contrary to $\mathbb E f^2=2$.

Now pass down to the least common ancestor of $A$. Each child there determines this same function and the values must agree under their coupling, since all descendant marginals are preserved. Suppose the distinct values have probabilities $p_1,\ldots,p_r$. Under the product of these child laws the matching blocks have measures $p_k^2$. The coupling puts mass $p_k$ on block $k$ and none elsewhere. Cauchy–Schwarz gives a contribution at least one per block to the mean squared density. Thus $r=2$, with equality throughout and constant density $1/p_k$ on each matching block.

The two probabilities must be equal. If one is less than $1/2$, choose a word from that smaller class on each side. Each has a compatible partner in the opposite larger class, by the half-mass assumption. These two cross pairs and the two matching pairs form a rectangle. Both matching entries are positive and compatible. Moving an equal small probability from each matching entry to the cross entry in its row preserves the marginals. The derivative of the squared-density objective is $-2(1/p_1+1/p_2)<0$, contradicting minimality.

Return to the ancestor of $S$. Its density now depends on $x$ only through a fair bit. Each column has mean one, so $0\le f\le2$. Since $\mathbb E f^2=2=2\mathbb E f$, it takes only the values zero and two. Every $y$ therefore selects one of the two bits. This selection is determined by each $y_j$ separately, since $f$ depends only on $(x_i,y_j)$ for every cross pair. Under the coupling all selected labels carry the same fair bit.

At every branching node of the subtree spanned by $S$, both children determine that bit. The matching-block calculation forces density two throughout the matching blocks and zero elsewhere. Nodes with only one selected child preserve its marginal. Induction therefore gives the law on $S$ by choosing a fair bit, then sampling independently from each row conditional on the bit. Its density relative to $\prod_{i\in S}\nu_i$ is $2^{|S|-1}$ on its support, giving $C_S(P)=1/2$. For $S$ equal to all rows this also gives the claimed partition, since every combination on a common side has positive probability and is legal.

## The two parameter ranges

For every $S$ with $C_S(P)>1/2$, choose a pair $e\subset S$ with $C_e(P)<1/2$. This is possible by part 1. Let $H_e$ be the sum of $C_S(P)-1/2$ over sets assigned to $e$. When $0\le t_i\le\delta\le1$, their total contribution in (2) is at most $\delta H_e\prod_{i\in e}t_i$. Choose $\delta>0$ so that $\delta H_e<1/2-C_e(P)$ at every such pair. The resulting comparison is strict whenever some pair below equality has both parameters positive.

For the other end, the density of $P$ against $\prod_i\nu_i$ factors into the successive coupling densities on its support. Its relative entropy is the sum over internal nodes of $\mathbb E_{\alpha\times\beta} f\log f$. Each term is at most $\log \mathbb E_{\alpha\times\beta} f^2\le\log 2$ by Jensen under the coupling. Conditioning the product law on legal words gives a lower bound $\log(2^n/Z)$ on the relative entropy. There are $n-1$ internal nodes, so $Z\ge2$.

At equality each coupling density must be two on its support, by equality in Jensen. A nonempty projection at a branching node is bounded pointwise by twice the product of the two child projections. Nodes with only one selected child disappear by marginalization. With $|S|-1$ branchings this gives $P_S\le 2^{|S|-1}\prod_{i\in S}\nu_i=\mu_S/2$. Squaring and summing with reciprocal product masses proves the comparison by (2).

If $Z>2$, take the law proportional to $\prod_i\mu_i$ on all legal words. Its full collision is $1/Z<1/2$. Divide (2) by $\prod_i t_i$. All proper-subset terms tend uniformly to zero as $\min_i t_i\to\infty$, proving the last assertion.

---

AI assistants developed and checked this argument under Sinity's direction. No independent human review is claimed. The [Lean supplement](README.md) covers the weighted expansion and the simultaneous projection test. The merge argument above has a written proof. CC BY 4.0.
