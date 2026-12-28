# Unequal links on a cycle

For Section 7 of [*Independent choices with load one half*](../paper/half-load.pdf), which replaces the [earlier paper](../paper/unequal-cycle-links.pdf) on this bound.

For independent draws in finite rows forming a simple cycle of length at least three, let βᵢ be the probability that row i participates in at least one conflict. Assume every label sees total forbidden probability at most 1/2 and each link has conflict probability at most 12/49. Then the probability P of avoiding all conflicts satisfies

    P ≥ ∏ᵢ (1 − βᵢ).

Links can have different probabilities, including zero. The result concerns the plain product. It gives no extra factor 1+βᵣ and makes no optimality claim.

## Replay

Use Lean 4.37.1 and the Mathlib revision in lake-manifest.json (58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). In this directory with Elan installed, fetch the pinned dependencies and their compiled cache, then check the single file.

    lake exe cache get
    ./check.sh

The file prints the type of Cycle.product_bound and the axiom dependencies of the results. The only expected axioms are propext, Classical.choice and Quot.sound, or a subset.

## Where the formal proof starts

Cycle.product_bound works with real numbers, finite sums and path masses. It takes Row and Paths data as hypotheses. The following identification with the sampling experiment is a hand proof.

Number the rows 0 through k, k ≥ 2. Double each probability mass. The doubled measure m on a row totals 2. Let eᵢ be the sum of products of doubled masses on conflicting pairs between i and its successor, wrapping k to 0. Thus eᵢ/4 is the link probability. Extend e by zero past k. At label v let r(v), s(v) be the forbidden doubled masses to the left and right. Their sum is at most 1. Summing m r and m s gives the incoming and outgoing e by counting pairs. Conditional independence of the two distinct neighbours gives

    2(1−βᵢ) = ∑ᵥ m(v) (1−r(v)/2) (1−s(v)/2).

Equivalently sum the triple masses directly, so null labels require no conditioning. This supplies Row, after numbering the labels in each row separately.

Let Z(i,n) be the allowed mass on n consecutive rows starting at i using only the internal path edges, with Z(i,0)=1 and Z(i,1)=2. Use these base values also outside the cycle and fill other unused entries arbitrarily. In a right extension of a prefix of length j+1 the candidate mass is twice its old mass. Among candidates violating the new edge, drop the restriction connecting the last pair to the preceding j rows. Their mass is then at most eⱼ Z(0,j). The left extension of a suffix ending at k−1 works identically. Finally start with the full path and subtract at most eₖ Z(1,k−1) for the closing conflict, dropping both restrictions connecting its endpoints to the interior. This remains valid for k=2, with a single interior row. Thus Paths holds with M=2^(k+1) P. No independence of adjacent clash events is used.

## Formal argument

* **periodic** uses an order-preserving self-map of sequences in [1/7,1]. Component i reads its predecessor j and returns 1−eⱼ/(1+tⱼ). The cap keeps it in the interval. A lattice fixed point has tₖ₊₁=t₀ and eᵢ=(1+tᵢ)(1−tᵢ₊₁). Only the first turn is needed.
* **load** bounds w=∑ m r s by u²L+(1−u)²R for every real u, where L and R are the incoming and outgoing masses. Indeed the excess at a label is (ur−(1−u)s)²+(1−r−s)(u²r+(1−u)²s). **harmonic** recovers w(L+R)≤LR by choosing u=R/(L+R) when the denominator is positive.
* **scalar** uses the supporting line directly. Put p,x,q equal to the previous, current and next t. Choose u=6/(13−7x), the optimizer at p=1/7 and R=48/49. Replacing R by its cap only increases the line. The slope in p is u²(1−x)≤2(1−x), so it suffices to check p=1/7. There the line equals (8/7)u(1−x). To bound it by 2(1−x)(1/7+q), use q≥(x+1/49)/(1+x). After clearing positive factors the surplus is a positive multiple of (x−1/7)(8−7x). No cancellation of 1−x is needed. **local_bound** expands the row identity to conclude 0≤2(1−βᵢ)≤1+q.
* **telescope** puts aᵢ=1+tᵢ and bᵢ=2−aᵢ. The right recurrence gives Z(0,j+1)≥aⱼ Z(0,j) by induction. For i<k set Dᵢ=Z(i,k−i)−bᵢ Z(i+1,k−i−1). The left recurrence gives Dᵢ≥aᵢ Dᵢ₊₁ with Dₖ₋₁=aₖ₋₁. Thus M≥Z(0,k+1)−aₖ b₀ Z(1,k−1)≥aₖ D₀≥∏ aᵢ. This avoids any comparison of ratios with subtracted terms.
* **product_bound** multiplies the local inequalities, rotates the product using tₖ₊₁=t₀ and cancels 2^(k+1).

**free_triangle** applies the theorem to a three-row instance with one label per row and no conflicts. **boundary** checks the cap and scalar threshold at p=x=q=1/7. For a hand check of local equality take row masses 96/49 and 2/49 with (r,s)=(1/2,1/2) and (0,0) respectively. This gives L=R=48/49 and w=24/49. This is a local moment example only.

The script needs Bash and Python 3. It elaborates a fresh temporary copy, then checks all nine axiom lists. Part B of [the paper](../paper/unequal-cycle-links.pdf), on nonadjacent exceptional rows, is a written proof only. The general periodic choice in that argument allows larger link masses than the formal periodic lemma.

Code is licensed under Apache 2.0 and prose under CC BY 4.0. AI systems developed the arguments, formal proofs and text under Sinity's direction. No independent human review.
