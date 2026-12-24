# Theorems 3.1 and 3.2 with d/10 in place of d/20

This note belongs to the paper "Counting independent transversals at twice the maximum degree". It has a written proof of the following statement.

This theorem is now proved in Lean (`Transversals.uniform_count_ten`, `component_count_ten`), and version 12 of the paper has a proof in Appendix G that follows the Lean proof. The note is kept as it was.

A better constant, $(d/9)^n$, has a written proof in Appendix A of the paper "Avoiding conflicts up to load one half" ([PDF](../paper/local-lemma.pdf)). It is not in Lean.

**Theorem.** Let $G$ be a graph of maximum degree at most $d$ with $n$ rows of $2d$ labels. Every nonempty component of the reconfiguration graph has at least $(d/10)^n$ independent transversals.

This is Theorem 3.2 with the better constant. By Haxell's theorem there is an independent transversal, so Theorem 3.1 follows too.

As in the paper, edges inside a row are discarded. A *move* changes the label of one row, and a component is a set of independent transversals joined by moves. Masses of labels are measured in units of $d$, so a row has mass $2$ and the neighbours of a label have mass at most $1$. A label *blocks* its neighbours; a label is *free* for a transversal $X$ if no label of $X$ in another row blocks it.

**Large $n$ is enough.** For $t$ disjoint copies of $G$ and $t$ copies of a component with $M$ elements we get a component with exactly $M^t$ elements, since a move concerns one copy. So it is enough to prove the bound for $n$ divisible by $36$, with an error factor $e^{o(n)}$ as $n\to\infty$ for fixed $d$: apply it to $tn$ rows, take the $t$-th root and let $t\to\infty$ through multiples of $36$.

The plan: a random palette gives a start $X$ whose labels are cheap. Then local moves give new labels to all rows but $n/4$. A fixed transversal $T$ is the result only with small probability, and these probabilities have sum $1$ over the component.

## 1. The palette

Let $0<\delta<1$ and $k>0$. Mark every label independently with probability $p=1-e^{-k/(2d)}$. Let $Z$ be a fixed transversal of the component.

**Claim.** Consider sets of rows $S=R\sqcup B$ with $|R|\ge\delta n$, independent choices $X$ of labels on $S$ that agree with $Z$ on $R$ and are marked on $B$, and independent sets $A$ of marked labels in $S$ such that every label of $X$ on $B$ blocks exactly one element of $A$, and every element of $A$ is blocked by a label of $X$ on $B$ and by none on $R$. Suppose that in every such case some marked label in $S$ has no neighbour in $X\cup A$. Then moves that only install marked labels lead from $Z$ to a transversal in which fewer than $\delta n$ rows keep their label from $Z$ without a mark.

*Proof.* A row is finished if its label is marked. Unfinished rows $R$ keep their label from $Z$. While $|R|\ge\delta n$, keep a list of independent marked labels $a_1,\dots,a_h$, the centres, with nonempty sets $B_i$: $B_i$ is the set of rows whose present label blocks $a_i$. With $B_0=R$ all these sets are disjoint, and $a_i$ lies in a row of $B_0\cup\dots\cup B_{i-1}$. At first $h=0$. Take $S=\bigcup_iB_i$, the present labels on $S$, and $A=\{a_1,\dots,a_h\}$; these satisfy the conditions of the claim. The hypothesis gives a marked label $y$ in $S$ without neighbours among them. It is not a centre and not a present label outside $R$, because those have neighbours there. If $y$ is blocked, then by rows outside $S$; add $y$ and these rows to the list. If $y$ is free, install it in its row, say in $B_j$. If $j=0$, one more row is finished, and we start again with an empty list. If $j>0$, delete all centres after $a_j$ and take the row out of $B_j$. The new label blocks no remaining centre. If $B_j$ is now empty, $a_j$ is free; take it off the list and install it in the same way, in an earlier set. In every round without a newly finished row the vector $(|B_1|,\dots,|B_h|)$, filled up with entries $n+1$, decreases lexicographically. So the procedure ends. ∎

**The probability that the hypothesis fails.** Suppose it fails for $R$, $B$, $X$, $A$, with $b=|B|$ and $a=|A|\le b$. An element of $A$ has a neighbour in $X$, and $X$ is independent, so it is not in $X$. The $a+b$ labels of $A$ and of $X$ on $B$ are therefore distinct. They are marked and have neighbours in $X\cup A$. The set $S$ has $2d(|R|+b)$ labels, and at most $d(|R|+b+a)$ of them have a neighbour in $X\cup A$. So at least $d\delta n$ labels in $S$ are not marked. These events are independent of the first, and the probability is at most $p^{a+b}e^{-k\delta n/2}$. The elements of $A$, the centres, have nonempty sets of blockers, which partition the labels of $X$ on $B$. Multiply the bound for each by
$$50^{|R|-\delta n}\,\lambda^{(1-\delta)n-b}\ge1,\qquad \lambda=k^2/102\ge1 .$$
For given centres and blockers the sum of $50^{|R|}$ over all $R$ outside $B$ is $51^{n-b}$. Each of the $2dn$ labels is a centre with a nonempty set of blockers among its at most $d$ neighbours, or no centre. So the sum of all bounds is at most
$$e^{-k\delta n/2}\,50^{-\delta n}\lambda^{(1-\delta)n}51^n\Bigl(1+p\bigl[(1+\tfrac p{51\lambda})^d-1\bigr]\Bigr)^{2dn}.$$
With $dp\le k/2$ and $k^2/(102\lambda)=1$ the logarithm, divided by $n$, is at most
$$-\frac{k\delta}2+(1-\delta)\log\frac{k^2}2+\delta\log\frac{51}{50}+k\,(e^{1/k}-1).\tag{1}$$

**Stages.** For $j\ge1$ put $\delta_j=\frac1{4\cdot3^j}$, $z_1=10.53$, $z_j=3j+7.75$ for $j\ge2$, and $k_j=2z_j/\delta_j$. The last term in (1) is less than $1.003$. The value of (1) is below $-0.018$ for $j=1$ and below $-0.008$ for $j=2$. For $j\ge3$ replace the two middle terms by $\log(k_j^2/2)$; the result is below $-0.05$ for $j=3$ and falls by more than $0.45$ with each step. So the failure probabilities of all stages have a sum that tends to $0$ as $n\to\infty$.

Start with any $J$ such that $\delta_Jn<1$ and a fixed transversal of the component. Use the claim for $j=J,J-1,\dots,1$, with new independent marks in each stage and the last transversal as $Z$. After stage $J$ fewer than $\delta_Jn<1$ rows are without a mark, so none is, and all costs below are finite. Let $X$ be the result. The *cost* $c(v)$ of a label is the least $j$ such that $v$ was marked in stage $j$, and $\infty$ if there is none. After stage $j$ fewer than $\delta_jn$ rows have a label of cost above $j$, and later stages do not change this, because they install labels of smaller cost. So for every set $D$ of $n/4$ rows
$$\sum_{i\in D}c(X_i)\le|D|+n\sum_j\delta_j=\tfrac32|D| .$$
Marks of different labels are independent. For a fixed label $v$
$$\mathbb E\,11^{-c(v)}\le\sum_j11^{-j}\frac{k_j}{2d}=\frac4d\sum_jz_j\Bigl(\frac3{11}\Bigr)^j<\frac{17.573}d .$$
So for a fixed transversal $T$ and a fixed $D$ all stages succeed and $X=T$ on $D$ with probability at most $(K/d)^{|D|}$, where $K=17.573\cdot11^{3/2}<641.5$.

## 2. Local moves

Now all rows are called unfinished again. In each step one unfinished row, the root, is given a new label, perhaps after changes in one or two finished rows, the helpers; then the root is finished. Let $R$ be the set of unfinished rows, $r=|R|$, $H$ the set of finished rows, and $X$ the present transversal. Let $f_i$ be the mass of the free labels $F_i$ in row $i$, $F=\sum_{i\in R}f_i$, $b_j=2-f_j$ for $j\in H$, and $B=\sum_{j\in H}b_j$. The present label of a row may be free too; to choose it changes nothing.

**Duplicates.** Let $\Delta_R$ and $\Delta_H$ be the sums, over the labels in rows of $R$ and of $H$, of (number of blockers $-1$) for the blocked labels, times $1/d$. The labels of $X$ have at most $dn$ neighbours, so
$$\Delta_R+\Delta_H\le n-(2r-F)-B .$$
Let $A$ be the mass of the labels in unfinished rows that no label of $X$ in $R$ blocks. Then $A\ge r$. Let $F,U,V$ be the masses of those among them with no, one and two blockers. A label with $q\ge3$ blockers gives at least two duplicates, so
$$2U+V\ge2A-2F-\Delta_R .\tag{2}$$

**Four kinds of steps.**
* *Direct*: a free label in a root. Total mass $F$.
* *Single*: a label $u$ in a root whose only blocker is in $j\in H$, and $y\in F_j$ not adjacent to $u$.
* *Fork*: a label $u$ in a root with exactly two blockers, in $j,k\in H$, and $y\in F_j$, $z\in F_k$, such that $u,y,z$ are not adjacent.
* *Chain*: a label $u$ in a root whose only blocker is in $j\in H$, a label $y$ of row $j$ not adjacent to $u$ whose only blocker is in $k\in H$, and $z\in F_k$ adjacent to neither. Here $k\ne j$.

The helpers are changed first, the last one in the list first, so all changes are moves in the component. For a label $u$ put $s_j=|N(u)\cap P_j|/d$, where $P_j$ is row $j$; so $\sum_js_j\le1$. Let $u_j$, $v_j$ be the masses of the labels in roots with one blocker, in row $j$, and with two blockers, one of them in row $j$. Let $l_j$ be the mass of the labels in rows of $H$ whose only blocker is in row $j$. Then $u_j+v_j+l_j\le1$.

**Singles and forks.** Give a single the weight $\frac1{2-s_j}$ and a fork the weight $\frac2{2-s_j-s_k}$, and let $S'$, $D'$ be the total weights, with one factor $1/d$ for each new label. Then
$$S'+D'\ge U+V-\sum_{j\in H}b_j(u_j+v_j).\tag{3}$$
For a single the labels $y$ have mass at least $2-b_j-s_j$, and $\frac{2-b_j-s_j}{2-s_j}\ge1-b_j$. For a fork let $s=s_j+s_k$ and $b=b_j+b_k\le1$; for $b>1$ there is nothing to show. The labels $y$ and $z$ have masses $\alpha\le\beta\le2$ with $\alpha+\beta\ge P=4-s-b\ge2$. The pairs that are not adjacent have mass at least $\alpha(\beta-1)$. For a given sum $\sigma=\alpha+\beta$ this is least at an end of the range of $\alpha$, where it is $\frac{\sigma(\sigma-2)}4$ or $\sigma-2$. Since $\sigma\le4$, the first is not larger, and it increases with $\sigma$. So the mass is at least $\frac{P(P-2)}4\ge\frac{2-s-b}2\ge\frac{(2-s)(1-b)}2$.

**Singles and chains.** Let $S$ and $L$ be the masses of singles and chains, without other weights. Then
$$S+L\ge U-(A-r)-\Delta_H-\sum_{k\in H}b_kl_k .\tag{4}$$
Fix $u$ with its only blocker in row $j$. The labels of row $j$ not adjacent to $u$ have mass at least $2-s_j$. The free ones count in $S$. Leave out those that a label of $X$ in $R$ blocks, of mass at most $t_j$, and those with several blockers, of mass at most the duplicates $e_j$ of row $j$; so $\sum_je_j=\Delta_H$. For each other $y$, with its only blocker in row $k$, the labels $z$ have mass at least $2-b_k-s_k-1$ (true also if this is negative). Let $w_{kj}\le1$ be the mass of the labels in row $j$ whose only blocker is in row $k$. The terms $s_k$ cost at most $\sum_{k\ne j}s_k\le1-s_j$. So $u$ contributes at least $1-t_j-e_j-\sum_kw_{kj}b_k$. The labels of $X$ in $R$ block mass $2r-A$ in the rows of $R$, so $\sum_jt_j\le r-(2r-A)=A-r$. Sum over $u$, with $u_j\le1$ and $\sum_jw_{kj}\le l_k$.

**Sum.** By (2), (3), (4) and $u_j+v_j+l_j\le1$,
$$3F+S'+D'+S+L\ \ge\ 3F+(2A-2F-\Delta_R)-(A-r)-\Delta_H-B\ \ge\ A+3r-n\ \ge\ 4r-n .\tag{5}$$

**Backwards.** Choose a step at random, independently of the marks, with probability proportional to its weight: $3$ for a direct one, $1+\frac1{2-s_j}$ for a single, $\frac2{2-s_j-s_k}$ for a fork, $1$ for a chain, each times $d^{-m}$, where $m$ is the number of new labels. Fix the transversal after the step and the root, with its new label $u$. Suppose also that the label of the root before the step is given. The old label of a helper is a neighbour of the new label whose blocker it was. So the total weight of the steps that lead there is at most $\frac Cd$ with
$$C\le3+2+\sum_j\frac{s_j}{2-s_j}+\sum_{j<k}\frac{2s_js_k}{2-s_j-s_k}\le5+1+\frac3{16}=\frac{99}{16}.$$
Here direct steps give $3$, the unweighted singles and the chains at most $1$ each. For the two sums, which increase with every $s_j$, we may assume $\sum_js_j=1$. Use $\frac2{2-t}\le1+t$ for $0\le t\le1$ and $\frac s{2-s}=\frac s2+\frac{s^2}{4-2s}$: they are at most $1+\sum_js_j^2(1-s_j)\bigl(1-\frac1{4-2s_j}\bigr)\le1+\frac34\cdot\frac14$.

So for $r>n/4$ the sum of the probabilities of a step into a given transversal, for a given root with a given old label and over all transversals before the step, is at most $\frac C{d(4r-n)}$. In the same way direct steps alone give $\frac1{d(2r-n)}$ for $r>n/2$, and direct steps and singles with weights $2$ and $1$ give $\frac3{d(3r-n)}$ for $r>n/3$. The reason is
$$F\ge2r-n+B,\qquad 2F+S\ge3r-n .$$
The first follows from $\Delta_R+\Delta_H\ge0$. A label with two or more blockers gives a duplicate, so $U\ge A-F-\Delta_R$. For a single there are labels $y$ of mass at least $2-b_j-s_j\ge1-b_j$, so $S\ge U-B$. Hence $2F+S\ge A+F-\Delta_R-B\ge A+2r-n\ge3r-n$.

Which of the three rules we use depends only on $r$. With $x=r/n$ and
$$h(x)=\max\Bigl(2x-1,\ x-\tfrac13,\ \tfrac{4x-1}C\Bigr)$$
the best of the three is at most $\frac1{nd\,h(x)}$.

## 3. The end

Do this until $n/4$ rows are left. Fix $T$ in the component. For an ordered list of $3n/4$ roots let $D$ be the set of the other rows. If the roots are chosen in this order and the end is $T$, then $X=T$ on $D$. Fix such an $X$ and the list. Before its step a root $i$ still has the label $X_i$. So we can sum backwards from $T$, one step at a time: the probabilities of all paths from $X$ to $T$ with this list have sum at most $\prod_r\frac1{nd\,h(r/n)}$. Then average over $X$. By Section 1 all stages succeed and $X=T$ on $D$ with probability at most $(K/d)^{n/4}$. Sum over all lists: $T$ is the end, and all stages of Section 1 succeed, with probability at most
$$\Bigl(\frac Kd\Bigr)^{n/4}\prod_{r=n/4+1}^n\frac r{nd\,h(r/n)}=\Bigl(\frac{e^{g+o(1)}K^{1/4}}d\Bigr)^n,\qquad g=\int_{1/4}^1\log\frac x{h(x)}\,dx .$$
(In each step the root is chosen together with its label, and (5) is a sum over all roots in $R$. There are $n!/(n/4)!$ lists, which gives the factors $r$.) The integrand has a logarithmic singularity at $x=\frac14$; it is integrable and monotone near it, so the sum over $r$ differs from $n$ times the integral by $o(n)$. For $C=7$ the integral is $\frac12\log2+\frac13\log3$, with breaks at $x=\frac49$ and $\frac23$. Its derivative with respect to $C$ is $\frac1{12(C-4)}$ for $\frac{99}{16}\le C\le7$, since the third term of $h$ is the largest for $\frac14<x<\frac{C/3-1}{C-4}$. So $e^{12g}=2^6\cdot3^4\cdot\frac{35}{48}=3780$, and
$$\bigl(e^gK^{1/4}\bigr)^{12}=3780\cdot641.5^3<10^{12}.$$
The sum over all $T$ in the component is the probability of success, $1-o(1)$. So the component has at least $(1-o(1))(d/C')^n$ elements for some $C'<10$. By the remark on copies this proves the theorem. ∎
