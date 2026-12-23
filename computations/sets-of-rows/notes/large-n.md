# Three and four clear rows for large n: proofs by hand

This note belongs to the paper "Clear rows: a counting conjecture for independent transversals". It proves two statements that the paper only mentions. Here $q_m=\mathbb E\binom um/\binom nm$.

**Theorem A.** For all systems with $n\ge511$ rows, $q_3\ge\frac12q_2$.

**Theorem B.** For all systems with $n\ge154$ rows, $\mathbb E\binom u4\ge\frac1{16}\binom n4$.

Theorem 5.5 of the paper has Theorem B for all $n\ge4$, with certificates that Lean has checked. The proof here needs no certificate, and it is not in Lean. The constants are chosen so that the reasons stay short. They are not optimized.

## 1. Notation and what is used from the paper

Loads are at most $\frac12$. For a label $x_i$ of row $i$ let $p_j(x_i)$ be the weight of its conflicts in row $j$ and $s(x_i)=\frac12-\sum_jp_j(x_i)\ge0$. For rows $i,j$ let $c$ be the indicator of $x_i\sim x_j$, $p=p_j(x_i)$, $p'=p_i(x_j)$, $a=\mathbb Ec$ and $\xi=c-p-p'+a$. Given one of its two labels, $\xi$ has mean $0$. Put $\sigma=4\mathbb E\xi^2-a$ for this pair of rows; the sum over all pairs is $\Sigma$. We write $\sigma_{ij},a_{ij},\xi_{ij}$ when the pair matters. Further
$$\tau_i=\mathbb Es(x_i),\quad\varphi_i=\tau_i-s(x_i),\quad g=\tfrac12\sum\tau_i,\quad \Theta=4\sum\mathbb E\varphi_i^2,\quad H=h-\mathbb Eh=\sum\xi_{ij}+\sum\varphi_i .$$
The number of conflicts at row $i$ is $h_i$, their total number is $h$, and
$$v=n-2h,\qquad V=v-\tfrac n2=2g-2H,\qquad P=\sum_i\tbinom{h_i}2 .$$
As $\sum a_{ij}=\mathbb Eh=\frac n4-g$, we have $g\le\frac n4$.

From Section 5 of the paper:

* (5.4): $\sigma=4\mathbb E(1-c)pp'+4\mathbb Ec(\frac12-p)(\frac12-p')+2\mathbb Ep(\frac12-p)+2\mathbb Ep'(\frac12-p')$, all four terms $\ge0$. Also $\sigma=4a^2+3a-4M$ with $M=\mathbb E(p^2+p'^2)$.
* $\mathbb EH^3=K_3+R_3$ with $8K_3\le\frac{21}2\Sigma$ (5.5) and $8R_3\le31g$. So $\mathbb EH^3\le\frac{21}{16}\Sigma+\frac{31}8g$.
* The formula for $\mathbb E(v)_3$ before (5.5), with $Q\ge(\frac{3n}2-3)(4g^2+\Theta)$.
* The lemma in the proof of Theorem 5.5. The paper calls the polynomial $\Phi$; here it is $\psi$: $\psi=(v)_4-2nPV^2\le(u)_4$ for $n\ge4$.

The $\xi_{ij}$ and $\varphi_i$ are uncorrelated, so
$$\mathbb EV^2=4g^2+4\operatorname{Var}h=\tfrac n4+\Sigma-g+4g^2+\Theta. \tag{1}$$
Here $4\sum\mathbb E\xi^2=\Sigma+\sum a=\Sigma+\frac n4-g$.

**Bounds for $\Sigma$.** $\mathbb E\xi^2=a-M+a^2\le a$, since $M\ge2a^2$. So $\sigma\le3a$ and $\Sigma\le\frac{3n}4$.

## 2. Labels with several conflicts

**Lemma 1.** $\mathbb EP\le\frac14\Sigma$ and $\mathbb E\,PV^2\le\frac14\Sigma\,(n+4g^2+44g+123)$.

*Proof.* Given $x_i$, the conflicts of row $i$ with the other rows are independent. So $\mathbb E\binom{h_i}2=\mathbb E\sum_{j<k}p_jp_k\le\frac12\mathbb E\sum_jp_j(\frac12-p_j)$. The last two terms of (5.4) give $\Sigma\ge2\sum_i\mathbb E\sum_jp_j(\frac12-p_j)$. This is the first claim.

For the second, $P$ is the sum of $c_{ij}c_{ik}$ over all $i$ and $j<k$. It is enough to bound the mean of $V^2$ given the labels $x_i,x_j,x_k$, if $c_{ij}=c_{ik}=1$. Fix these three labels.

*Mean.* The three labels have $2$ or $3$ conflicts with each other. They have on average between $0$ and $\frac32$ conflicts with the other rows, since each load is at most $\frac12$. The other pairs of rows contribute what they contribute to $\mathbb Eh$. The pairs that meet $\{i,j,k\}$ contribute between $0$ and $\frac32$ to $\mathbb Eh$. So the mean of $h$ changes by a number in $[2-\frac32,\,3+\frac32]=[\frac12,\frac92]$. The mean of $V$ lies in $[2g-9,2g-1]$, and its square is at most $(2g+9)^2$.

*Variance.* For another row $q$ let $r_q$ be the number of conflicts of $x_q$ with the three labels, and $\ell_q$ the load of $x_q$ in the rows other than $i,j,k$. As in (1), the variance of $h$ is the sum of $\mathbb E\xi^2$ over the pairs of other rows and of $\operatorname{Var}(r_q+\ell_q)$ over $q$.

* The first sum is at most $\sum a\le\frac n4$.
* $\operatorname{Var}r_q\le\mathbb Er_q^2\le3\mathbb Er_q$, and $\sum\mathbb Er_q\le\frac32$. So $\sum\operatorname{Var}r_q\le\frac92$.
* $\operatorname{Var}\ell_q\le\mathbb E(\frac12-\ell_q)^2\le\frac12\mathbb E(\frac12-\ell_q)=\frac12(\tau_q+a_{qi}+a_{qj}+a_{qk})$. The sum is at most $\frac12(2g+\frac32)=g+\frac34$.

With $\operatorname{Var}(r+\ell)\le2\operatorname{Var}r+2\operatorname{Var}\ell$ the variance of $h$ is at most $\frac n4+9+2g+\frac32$, and that of $V$ at most $n+8g+42$. Add $(2g+9)^2=4g^2+36g+81$. ∎

## 3. Proof of Theorem A

The claim is $2\mathbb E(u)_3\ge(n-2)\mathbb E(u)_2$, that is $\mathbb EF(u)\ge0$ for $F(k)=k(k-1)(2k-n-2)$.

*Step 1: $v$ in place of $u$.* By (1), $\mathbb E(v)_2=\frac14n(n-1)+\Sigma+(2n-3)g+4g^2+\Theta$. With the formula for $\mathbb E(v)_3$,
$$\mathbb EF(v)\ \ge\ 2(n-2)\Sigma-16K_3+\bigl[3n^2-15n+14-(n-2)(2n-3)\bigr]g-16R_3+2(n-2)(4g^2+\Theta).$$
As $16K_3\le21\Sigma$ and $16R_3\le62g$,
$$\mathbb EF(v)\ \ge\ (2n-25)\Sigma+(n^2-8n-54)g+(8n-16)g^2. \tag{2}$$

*Step 2: $F(u)\ge F(v)-\gamma PV^2$ with $\gamma=6\bigl(\frac{n+4}{n-8}\bigr)^2$, for $n>8$.* We have $F'(k)=6k^2-2(n+4)k+n+2$. This is positive for $k\le0$ and for $k\ge\frac{n+4}3$, and always at least $-\frac16(n+4)^2$. As $u\ge v$, we get $F(v)-F(u)\le\frac16(n+4)^2(u-v)$, and $F(v)\le F(u)$ if $v\ge\frac{n+4}3$. If $v<\frac{n+4}3$, then $|V|\ge\frac{n-8}6$, so $1\le36V^2/(n-8)^2$. Finally $u-v=\sum_i\max(h_i-1,0)\le P$.

*Step 3.* By Lemma 1, $\Sigma\le\frac{3n}4$ and (2), $\mathbb EF(u)$ is at least
$$\Bigl[2n-25-\tfrac\gamma4(n+123)\Bigr]\Sigma+\Bigl[n^2-8n-54-\tfrac{33}4\gamma n\Bigr]g+\Bigl[8n-16-\tfrac34\gamma n\Bigr]g^2 .$$
(The parts $44g$ and $4g^2$ of Lemma 1 give $11\gamma g\Sigma\le\frac{33}4\gamma ng$ and $\gamma g^2\Sigma\le\frac34\gamma ng^2$.)

For $n=511$: $\gamma=6(\frac{515}{503})^2<6.2898$. The brackets are at least $997-996.94>0$, $256{,}979-26{,}517>0$ and $4072-2411>0$. For larger $n$ they stay positive: $\gamma$ decreases with $n$, and $\frac{2n-25}{n+123}$, $n-8-\frac{54}n$ and $8-\frac{16}n$ increase. ∎

At $n=510$ the first bracket is negative, so this proof does not reach further.

## 4. Every pair of rows is nearly without conflicts or close to a pair of the ring

**Lemma 2.** (E1) $\sigma\ge a\,|1-4a|$ for every pair of rows.

(E2) Let $\frac18<a<\frac38$, let $A$ be the set of labels of row $i$ with $p>\frac14$ and $B$ the set of labels of row $j$ with $p'>\frac14$, and $\eta=(1_A-\frac12)(1_B-\frac12)$. Then $\mathbb E|\xi-\eta|\le6\sigma$, and the weights of $A$ and $B$ differ from $\frac12$ by at most $8\sigma$.

*Proof.* (E1) Let $\rho=\mathbb Ecpp'$. The first two terms of (5.4) give $\rho\le a^2$ and $\rho\ge\frac M2-\frac a4$. So $4M\le8a^2+2a$ and $\sigma\ge a-4a^2$. Also $p,p'\le\frac12$ gives $M\le a$, so $\sigma\ge4a^2-a$.

(E2) Put $X=\mathbb E(1-c)pp'$ and $Y=\mathbb Ep(\frac12-p)+\mathbb Ep'(\frac12-p')$. By (5.4), $\sigma\ge4X+2Y$. For $0\le p\le\frac12$ we have $|p-\frac12 1_A|\le4p(\frac12-p)$, because one of $p,\frac12-p$ is at least $\frac14$. So $\mathbb E|p-\frac121_A|+\mathbb E|p'-\frac121_B|\le4Y$. On $A\times B$ we have $pp'>\frac1{16}$, so $\mathbb E(1-c)1_A1_B\le16X$. Outside, $\mathbb Ec\,1_{x\notin A}=\mathbb Ep\,1_{x\notin A}$ and the same for $B$, together at most $4Y$. So $\mathbb E|c-1_A1_B|\le16X+4Y$. By (E1), $|a-\frac14|\le\frac\sigma{4a}\le2\sigma$. As
$$\xi-\eta=(c-1_A1_B)-(p-\tfrac121_A)-(p'-\tfrac121_B)+(a-\tfrac14),$$
we get $\mathbb E|\xi-\eta|\le16X+8Y+2\sigma\le6\sigma$. Let $w$ be the weight of $A$. Then $|a-\frac w2|\le\mathbb E|p-\frac121_A|\le4Y\le2\sigma$, so $|w-\frac12|\le2(2\sigma+2\sigma)$. ∎

In the ring $\xi=\eta$ for neighbours, and $\xi=0$ for all other pairs. The error in (E2) is linear in $\sigma$. This keeps the constants below moderate.

## 5. The fourth cumulant

Let $\kappa=\mathbb EH^4-3(\mathbb EH^2)^2$. For the ring with at least five rows, $16\kappa=-\frac n8$: by (1.2) of the paper the first four moments of $u$ are those of the number of heads of $n$ independent fair coins, whose fourth cumulant is $-\frac n8$, and there $u-\frac n2=V=-2H$.

**Lemma 3.** $16\kappa+\frac n8\ \ge\ -9833\,\Sigma-12900\,g$.

*Simple bounds.* We use the following.

* (a) $-1\le\xi\le1+a\le\frac32$, $|\varphi_i|\le\frac12$ and $\mathbb E|\varphi_i|\le2\tau_i$.
* (b) $\mathbb E|\xi|\le4a$, and $\sum_j\mathbb E[|\xi_{ij}|\,|\,x_i]\le2$. For $|\xi|\le|c-p|+|p'-a|$. Given $x_i$ the first has mean $2p(1-p)\le2p$, the second at most $2a$.
* (c) Let $W_{ij}(x)=\mathbb E[\xi_{ij}^2\,|\,x_i=x]$. This is the variance of $c-p'$ for fixed $x$. As $-\frac12\le c-p'\le1$, it is at most $\frac14(\frac32)^2=\frac9{16}$. It is also at most $\mathbb E[(c-p')^2|x]\le p+\frac a2$. So $\sum_jW_{ij}(x)\le\frac34$.
* (d) For fixed $x_i,x_j$ the mean of $|\xi_{ik}\xi_{jk}|$ over $x_k$ is at most $\frac12(W_{ik}+W_{jk})$, by $2|yz|\le y^2+z^2$. It is at most $\frac9{16}$, and its sum over $k$ is at most $\frac34$. The mean of $|\xi_{ik}|$ for fixed $x_i$ is at most $\frac34$, by the Cauchy-Schwarz inequality and $W\le\frac9{16}$.

*Expansion.* Expand $H^4$ into products of four factors $\xi_{ij},\varphi_i$. A product has mean $0$ if some row occurs in only one of its factors, and that factor occurs once. The products with two equal pairs or four equal factors, together with $-3(\mathbb EH^2)^2$, give
$$\sum_Y\bigl(\mathbb EY^4-3(\mathbb EY^2)^2\bigr)+3\sum_{Y\ne Z}\operatorname{Cov}(Y^2,Z^2),$$
where $Y,Z$ run over all $\xi_{ij}$ and $\varphi_i$. The remaining products are
$$\begin{aligned}&12\,\xi_{ij}\varphi_i\varphi_j(\varphi_i+\varphi_j),\quad12\,\xi_{ij}^2\varphi_i\varphi_j,\quad24\,\xi_{ij}\xi_{jk}\varphi_i\varphi_k,\quad4\,\xi_{ij}^3(\varphi_i+\varphi_j),\quad12\,\xi_{ij}^2\xi_{jk}\varphi_k,\\&24\,\xi_{ij}\xi_{jk}\xi_{ik}(\varphi_i+\varphi_j+\varphi_k),\quad12\,\xi_{ij}\xi_{jk}\xi_{ik}(\xi_{ij}+\xi_{jk}+\xi_{ik}),\quad24\,\xi_{ij}\xi_{jk}\xi_{kl}\xi_{li}.\end{aligned}$$
The sums are over pairs, paths, triangles and 4-cycles of rows, each taken once, and in the fifth product over all ordered triples $(i,j,k)$. The numbers count the orders of the four factors.

*Covariances.* If $Y\ne Z$ have a common row, it is one row $i$, and given $x_i$ they are independent. So the covariances at row $i$ are those of functions of $x_i$, namely of the $W_{ij}$ and of $\varphi_i^2$. Their sum over $Y\ne Z$ is the variance of the sum of these functions minus the sum of their variances. We drop the first. So the first two sums are at least
$$\sum_{i<j}\bigl[\mathbb E\xi^4+3(\mathbb E\xi^2)^2-3\mathbb EW_{ij}^2-3\mathbb EW_{ji}^2\bigr]-2\sum_i\mathbb E\varphi_i^4 .\tag{3}$$
For the pairs we used $-3(\mathbb E\xi^2)^2+3(\mathbb E\xi^2)^2+3(\mathbb E\xi^2)^2$, since $W_{ij}$ and $W_{ji}$ have mean $\mathbb E\xi^2$.

**Step 1: everything with $\varphi$.** In (3), $2\mathbb E\varphi_i^4\le\frac14\mathbb E|\varphi_i|\le\frac12\tau_i$; the sum is at most $g$. For the products we take out one factor $\mathbb E|\varphi|\le2\tau$, and use (a) and (b) for the others. Remember $\sum\tau_i=2g$.

| product | bound for one $\varphi_i$, times $2\tau_i$ | sum |
|---|---|---|
| $12\,\xi\varphi_i\varphi_j(\varphi_i+\varphi_j)$ | $12\cdot\frac12\cdot\frac12\cdot2=6$ | $24g$ |
| $12\,\xi^2\varphi_i\varphi_j$ | $\frac12\cdot12\cdot\frac12\cdot\frac32\cdot2=9$ | $36g$ |
| $24\,\xi_{ij}\xi_{jk}\varphi_i\varphi_k$ | $\frac12\cdot24\cdot\frac12\cdot2\cdot2=24$ | $96g$ |
| $4\,\xi^3(\varphi_i+\varphi_j)$ | $4\cdot(\frac32)^2\cdot2=18$ | $72g$ |
| $12\,\xi_{ij}^2\xi_{jk}\varphi_k$ | $12\cdot2\cdot\frac32\cdot2=72$ | $288g$ |
| $24\,\xi\xi\xi\,\varphi$ | $24\cdot\frac12\cdot\frac32\cdot2\cdot2=72$ | $288g$ |

(The factors $\frac12$ in front of $12$, $24$ and $24$ in lines 2, 3 and 6 are there because each product is reached from two sides. In line 1 the factors are $|\varphi_i|\le\frac12$ and $|\varphi_j|\le\frac12$. In line 5 the sum of the means of $|\xi_{jk}|$ over $j$ gives $2$, and with $\xi_{ij}^2\le\frac32|\xi_{ij}|$ the sum over $i$ gives $\frac32\cdot2$.) The sum is $804g$. With $g$ from (3) and the factor $16$ this is $16\cdot805g=12880g\le12900g$.

From now on we use $\frac n8=\frac12\sum a_{ij}+\frac g2\ge\frac12\sum a_{ij}$, and give each pair its part $\frac a2$. A pair with $\frac18<a<\frac38$ is called *large*. For any other pair $|1-4a|\ge\frac12$, so $a\le2\sigma$ by (E1).

**Step 2: single pairs.** *Large pairs.* As $(\xi^2-\frac1{16})^2\ge0$, $\mathbb E\xi^4\ge\frac18\mathbb E\xi^2-\frac1{256}$. Also $\mathbb E\xi^2=\frac14(\sigma+a)\ge\frac a4$. By (E2) and $|\xi|\le1+a\le\frac{11}8$,
$$\mathbb E|W_{ij}-\tfrac1{16}|\le\mathbb E|\xi^2-\eta^2|\le(\tfrac{11}8+\tfrac14)\cdot6\sigma=9.75\sigma .\tag{4}$$
As $W_{ij}+\frac1{16}\le\frac58$, $\mathbb EW_{ij}^2\le\frac1{256}+6.1\sigma$. So
$$16\,[\dots]+\tfrac a2\ \ge\ 16\Bigl(\tfrac a{32}-\tfrac7{256}+\tfrac{3a^2}{16}-36.6\sigma\Bigr)+\tfrac a2=a+3a^2-\tfrac7{16}-585.6\sigma .$$
The polynomial $a+3a^2-\frac7{16}$ is $0$ at $a=\frac14$ and has slope at most $1+\frac{18}8=3.25$. As $|a-\frac14|\le2\sigma$, it is at least $-6.5\sigma$. So a large pair gives at least $-592.1\,\sigma$ here.

*Other pairs.* Here $\mathbb E\xi^2=\frac14(\sigma+a)\le\frac34\sigma$, and $\mathbb EW^2\le\frac9{16}\mathbb E\xi^2$. The bracket in (3) is at least $-6\cdot\frac9{16}\cdot\frac34\sigma$. Times $16$ this is $-40.5\,\sigma$.

**Step 3: triangles and 4-cycles with a pair that is not large.** We charge each triangle and each 4-cycle to one of its pairs that is not large. Let $e=ij$ be such a pair. By (b), $\mathbb E|\xi_e|\le4a\le8\sigma$.

* *Triangles.* The three $|\xi|$ in the bracket have sum at most $\frac92$. By (d) the sum over the third row gives $\frac34$. So the triangles with $e$ contribute at most $16\cdot12\cdot\frac92\cdot\frac34\cdot8\sigma=5184\,\sigma$.
* *4-cycles* $i,j,k,l$. By (d) the sum over $l$ of the mean of $|\xi_{kl}\xi_{li}|$ is at most $\frac34$, and by (b) the sum over $k$ of the mean of $|\xi_{jk}|$ is at most $2$. This gives $16\cdot24\cdot2\cdot\frac34\cdot8\sigma=4608\,\sigma$.

**Step 4: triangles and 4-cycles in which all pairs are large.** As $\sum_ja_{ij}\le\frac12$, a row is in at most three large pairs, since each of them has $a>\frac18$. So a large pair is in at most $2$ such triangles and $4$ such 4-cycles.

*Triangles.* Take the product $\xi_e^2\xi_f\xi_{f'}$ and replace $\xi$ by $\eta$ in this order.

1. $\xi_e^2$ by $\eta_e^2=\frac1{16}$. By (4) and (d) this costs at most $9.75\sigma_e\cdot\frac9{16}\le5.49\sigma_e$.
2. $\xi_f$ by $\eta_f$, with $\frac1{16}$ in front. By (d) this costs at most $\frac1{16}\cdot\frac34\cdot6\sigma_f\le0.29\sigma_f$.
3. $\xi_{f'}$ by $\eta_{f'}$. As $|\eta_f|=\frac14$, this costs at most $\frac1{64}\cdot6\sigma_{f'}\le0.1\sigma_{f'}$.

(The order matters.) What remains is $\frac1{16}\mathbb E\eta_f\eta_{f'}$. This is a product over the three rows. The row that $f$ shares with $e$ gives $w-\frac12$, at most $8\sigma_f$ in absolute value. The row that $f'$ shares with $e$ gives at most $\frac12$, the row common to $f$ and $f'$ at most $\frac14$. So it is at most $\frac{\sigma_f}{16}$. The bracket contains three products, one for each choice of $e$. Choose $f,f'$ so that each pair of the triangle is once $e$, once $f$ and once $f'$. Then each pair pays at most $5.49+0.29+0.1+0.07=5.95$ times its $\sigma$; we use $6$. Two triangles and the factor $16\cdot12$ give at most $2304\,\sigma$.

*4-cycles.* Replace the four $\xi$ by $\eta$ one after the other. For fixed labels of the pair in question, the mean of the product of the other three factors is at most $\frac34\cdot\frac9{16}<0.422$, by (d): if the pair is $i,j$, take first the mean over $x_l$, at most $\frac9{16}$, and then over $x_k$, at most $\frac34$. A factor that is already replaced has $|\eta|=\frac14$, which is below the bounds used. So each pair pays at most $6\cdot0.422\,\sigma\le2.532\,\sigma$. What remains is $\mathbb E\eta\eta\eta\eta$, a product over the four rows. In one row let $A,A'$ be the two sets of (E2), with weights $w,w'$. They are disjoint, since a label in both would have load more than $\frac12$. So the factor of this row is
$$\mathbb E(1_A-\tfrac12)(1_{A'}-\tfrac12)=\tfrac14-\tfrac12(w+w').$$
If $w+w'\ge\frac12$ in all four rows, no factor is positive and the product is at least $0$. Otherwise some weight is less than $\frac14$. Then $8\sigma>\frac14$ for its pair, and as all factors are at most $\frac14$ in absolute value ($w+w'\le1$, because $A$ and $A'$ are disjoint), the product is at least $-\frac1{256}\ge-\frac\sigma8$. So each pair pays at most $2.66\,\sigma$. Four 4-cycles and the factor $16\cdot24$ give at most $4086\,\sigma$.

*Sum.* A large pair pays at most $592.1+2304+4086<6983$ times its $\sigma$. Any other pair pays at most $40.5+5184+4608<9833$. ∎

## 6. Proof of Theorem B

As $\psi\le(u)_4$, it is enough to bound $\mathbb E\psi=\mathbb E(v)_4-2n\,\mathbb EPV^2$. With $v=V+\frac n2$,
$$(v)_4=V^4+(2n-6)V^3+\bigl(\tfrac32n^2-9n+11\bigr)V^2+\bigl(\tfrac12n^3-\tfrac92n^2+11n-6\bigr)V+\bigl(\tfrac n2\bigr)_4 .$$
If one puts $0,\frac n4,0$ and $\frac{3n^2}{16}-\frac n8$ for the means of $V,V^2,V^3,V^4$, the result is $\frac1{16}(n)_4$. As $\mathbb EV=2g$, this and (1) give
$$\begin{aligned}\mathbb E(v)_4-\tfrac1{16}(n)_4=\ &\bigl[\mathbb EV^4-\tfrac{3n^2}{16}+\tfrac n8\bigr]+(2n-6)\,\mathbb EV^3\\&+\bigl(\tfrac32n^2-9n+11\bigr)(\Sigma-g+4g^2+\Theta)+(n^3-9n^2+22n-12)\,g .\end{aligned}$$

*Third power.* $\mathbb EV^3=8g^3+24g\operatorname{Var}h-8\mathbb EH^3\ge-\frac{21}2\Sigma-31g$.

*Fourth power.* $\mathbb EV^4=16g^4+96g^2\operatorname{Var}h-64g\,\mathbb EH^3+48(\operatorname{Var}h)^2+16\kappa$.

* The first two terms are at least $0$.
* $64g\,\mathbb EH^3\le84g\Sigma+248g^2\le63ng+62ng$, by $\Sigma\le\frac{3n}4$ and $g\le\frac n4$.
* $48(\operatorname{Var}h)^2=3(\frac n4+\Sigma-g+\Theta)^2\ge\frac{3n^2}{16}+\frac{3n}2(\Sigma-g)$, by $y^2\ge y_0^2+2y_0(y-y_0)$ with $y_0=\frac n4$.
* $16\kappa+\frac n8$ is bounded by Lemma 3.

*Several conflicts.* By Lemma 1, $\Sigma\le\frac{3n}4$ and $g\le\frac n4$,
$$2n\,\mathbb EPV^2\le\tfrac n2\Sigma(n+123)+22n\,g\Sigma+2n\,g^2\Sigma\le\bigl(\tfrac{n^2}2+61.5n\bigr)\Sigma+16.5n^2g+1.5n^2g^2 .$$
The last term is at most $4(\frac32n^2-9n+11)g^2$ for $n\ge8$.

*Sum.* The coefficients are

| | of $\Sigma$ | of $g$ |
|---|---|---|
| $\mathbb EV^4$ without $\kappa$ | $\frac32n$ | $-\frac32n-125n$ |
| $(2n-6)\mathbb EV^3$ | $-21n+63$ | $-62n+186$ |
| $V^2$ | $\frac32n^2-9n+11$ | $-\frac32n^2+9n-11$ |
| $V$ | | $n^3-9n^2+22n-12$ |
| $-2n\,\mathbb EPV^2$ | $-\frac12n^2-61.5n$ | $-16.5n^2$ |
| sum | $n^2-90n+74$ | $n^3-27n^2-157.5n+163$ |

So
$$\mathbb E(u)_4-\tfrac1{16}(n)_4\ \ge\ (n^2-90n+74-9833)\,\Sigma+(n^3-27n^2-157.5n+163-12900)\,g .$$
For $n=154$ the coefficients are $9930-9833=97$ and $2{,}987{,}677+163-12{,}900>0$. The first increases for $n\ge45$. The second is $n(n^2-27n-157.5)-12737$, and both factors increase and are positive for $n\ge154$. ∎

At $n=153$ the first coefficient is $-120$, so this proof does not reach further.

## 7. A test

The program `test_large_n.py` computes both sides of the statements in this note with exact fractions, for random systems and systems near the ring with four to six rows. It tests formulas (1), (2) and (4), (E1), (E2), the bounds (c), step 2 of Lemma 3, the expansion of $\kappa$, Lemmas 1 and 3 as a whole and the expansion of $(v)_4$. Steps 3 and 4 of Lemma 3 are tested only through its statement. The systems are small and the bounds are far from sharp there. So the program can find slips in the formulas, but it is not part of the proof.
