# Two conditional Lean proofs

Run bash lean-energy/Bounds/check.sh from the repository root with the pinned dependencies available in lean-energy. The script compiles both files in a fresh temporary directory and checks every theorem dependency report against the three standard axioms.

## Counting independent transversals with three helpers

[Balance.lean](Balance.lean) treats the count in [Section 6 of the first edition](https://github.com/Sinity/independent-transversals/blob/98311fdd44b7761c3bca377e0a40574a9ba3c67b/paper/helper-bounds.pdf). Take the right-hand profile value at every breakpoint.

Take any nonempty finite index type X of words, any finite row set J of size n and positive masses on the labels actually used. Put q(y) equal to the product of those masses, M equal to their sum over words, and b(x,y,i) equal to the reciprocal label mass on a match and zero otherwise. The potential V(x,t) is the q-weighted sum of the agreement products. It is M times the potential for the normalized product-mass target. Omitting a row removes its agreement factor only, retaining the **full** q(y).

Balance.count_from_tail (line 247) takes a positive start a, a bound min V(x,a) ≤ Aⁿ M, and a continuous G on [a,∞) tending to zero with right derivative −g(t)/t. At every t ≥ a one minimizing word must satisfy ∑ᵢ V₋ᵢ(x,t) ≥ n g(t) V(x,t). It proves

    1 ≤ (exp(−G(a)) A/a)ⁿ M.

The palette substitution is A = exp(L₀)(1+Za). For positive C = exp(−G(a)) A/a, any D > C, n > 0 and common mass 1/d with d > 0, Balance.strict_count gives |X| > (d/D)ⁿ. Index each distinct word once to count a family. The abstract result also permits repeated words with multiplicity.

Balance.derivative differentiates the finite product sum. Balance.fence compares the minimum of finitely many continuous branches with a constant by bounding right slopes at an active branch. Balance.envelope applies this to H(t)V(x,t), where count_from_tail supplies H(t) = (exp(−G(t))/t)ⁿ. At ties one qualifying minimizer suffices. No enumeration of polynomial crossings is needed. Balance.diagonal proves V(x,t) ≥ tⁿ for every x at t ≥ 0, and Balance.weighted_count passes to the limit. Balance.singleton_check instantiates the latter with one word and one unit-mass row, H(t)=1/t, a=1, g=0 and C=2.

Balance.correction (line 158) independently proves the sufficient test for the improved tail. For 0 ≤ t ≤ u, y ≥ 0, y(1+u+y) ≤ 1 and B > 0 solving B²+(1+t)B=1, take c ≤ t and c ≤ 2y(1+y)/(2+u). Then s=1/(1+2t−c) is positive and satisfies both upper tests in Section 3 of that edition. The root is an input. Necessity and the numerical table are outside this lemma.

## Scope

The graph switching arguments, palette initialization, proof of the profile for closed families, construction and evaluation of the piecewise tail, and numerical rounding to 5.973 remain outside Lean. This file does not establish an unconditional graph count or the optimized-energy extension. The unconditional count, with the constant 4.71, is proved in [`lean-helper-bounds`](../../lean-helper-bounds/), which contains a copy of Balance.lean.

## Weighted projection kernels

[Weighted.lean](Weighted.lean) is a standalone supplement to Section 3 of
[*Projection laws on weighted row forests*](https://github.com/Sinity/independent-transversals/blob/0a95e65e13cfaea6b35bc576860ef64460a8ece3/paper/forest-laws.pdf).
The fixed-join identities and distinguished block reduction are additional results.
Sinity directed this AI-assisted formalization. Lean checks the statements
below. No independent human review is claimed.

Both files use Lean 4.37.1
and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. No local
modules are needed. The last commands print theorem types and dependencies.

The file proves a **conditional reduction** for arbitrary finite weighted
branching and two exact identities for a fixed join. It does not construct
edge couplings, prove local inequalities (2), (3) and (4), or encode the graph,
its legal words or the correspondence between rerootings.

## How to read the statements

All names are in namespace `Weighted`. Take row probabilities p and s,
positive and summing to one. A matrix K is indexed by two copies of a row.
For conditional record probabilities v(x,i) set a(i) equal to the reciprocal
product of the masses of the recorded labels, each mass twice its row
probability. Then

    overlap a v (x,y) = Σᵢ a(i) v(x,i) v(y,i).

This is the conditional Gram matrix in the manuscript. Averaging it against
two independent root labels gives `q p K`, the weighted collision. This
normalization is also the square expansion in
`Agreement.weighted_collision_sq` with row weights 1/μ. The alphabets for
the two sides of a join may differ and may include impossible records of
probability zero. For an empty record take a single outcome of weight and
probability one, giving J.

* `join_hidden` expands the collision of the mixture of the conditional
  products v(x,i)u(x,j). `join_recorded` retains x with reciprocal mass
  1/(2p(x)). Thus the exact thresholds are 1/2 for the hidden quadratic
  form and 1 for the recorded weighted diagonal sum. The hidden empty–empty
  test is excluded. These identities are algebraic, including for
  unnormalized tables. Conditional independence is encoded in the product
  inside the square. No assertion is made for alternative couplings.
* `Node.join` proves both profile tests. Its hidden conclusion requires the
  old bound. Its recorded conclusion also covers an empty exterior.
  `profile` proves the hidden test for an exterior Gram matrix R already
  passing the hidden test and a new kernel satisfying `Bound`. Its budget
  is the profile inequality against every allowed diagonal. For an empty
  exterior the premise fails, so use the new tree's own projection bound.
  The recorded test uses the same budget with the actual new diagonal
  whenever admissible, or follows directly from `Safe` by testing with
  the exterior Gram matrix.

## Weighted recursion

Write F(x,i)=s(i)f(x,i) for a conditional transition. Then `push F K`
is F K Fᵀ. The diagonal comparison kernel `D p w` has entries w(x)/(2p(x))
on the diagonal. It already includes the factor 1/2. Test vectors r
include the row probability, so substituting r(x)=p(x)g(x) into
`Transfer` gives the manuscript's hidden transfer inequality divided
by two. Since p is positive this tests all nonnegative vectors. The
mixture coefficient and weight must be chosen **before** the test vector.

`Test` is the cone of finite nonnegative combinations of rank-one
quadratic tests. `Bound p B K` says any common upper bound for a test on
J and every D(p,w) with w in B holds on K. It requires no extraction of
a convex decomposition. `Safe p A B R` makes the analogous assertion
for D(p,w) times R entrywise, with input w in A and only diagonal
comparators in B. `Test.pull` and `Test.schur` explain why the test class
survives transitions and multiplication by nonnegative Gram matrices.

For load l in [0,1/2], `Adm p l` is exactly the nonnegative weights of
mean at most one bounded by 1/(1−l/2). `Node p l R` packages the Gram
representation, hidden bound and diagonal assertion for **every** spare
load v with v+l in range. The recursion at a vertex is as follows.

1. `empty` starts with J at load zero.
2. `Node.attach` adds a child with Gram kernel K and bound for class C.
   Use the child's downstream admissible class for C. The local hypotheses
   are the pointwise bound on m(x)=push F (D s z) x x, the mean bound on
   w m for w admissible at 1/2−u, and `Transfer`, all for every z in C.
   Here u is the load of this edge. The first two bounds are exactly the
   secant and two-sided estimates after dividing by two. The proof uses
   (1−v/2)(1−u/2) ≥ 1−(v+u)/2. A child with less remaining load uses
   `mono` to fit the edge allowance. The abstract `extend` step needs no
   transfer for a vertex known to be recorded.
3. `Node.diagonal` proves that the actual branch diagonal is admissible,
   including the conditional pointwise bound. At a hidden vertex pass on the Gram and bound fields. At a recorded
   vertex `Node.finish` returns both for D(p,1) times R and proves the
   collision bound at that root. The more general `root` needs only
   the diagonal assertion. `first_record` proves equality for a lone
   recorded row, including a one-label row.

These rules allow any finite number of applications. To apply them to
each nonempty mask, choose a recorded root in each met component of the
same Markov law. Identifying the kernels with those of that law, proving
the local estimates in each orientation, and multiplying independent
component costs are manuscript steps. The file makes no unconditional
existence claim for arbitrary systems.

## Distinguished block reduction

The separate lemma `envelope` fixes a recorded word and one met block.
It works directly in mass-two density units. X is that block's input,
I indexes the other met blocks, Y is their input alphabet (pad with
zero masses), and S indexes joint sign choices. Put the distinguished
input mass and conditional joint sign probability into k, together with
its conditional density. Put each other input mass into its own density
g and majorant H. Unobserved input randomness may be included in S.
The hypothesis `fair` is the resulting cancellation after averaging
signs. Only this equality is used. It holds for a conditionally fair
distinguished sign with a local two-option average. Each H must have sum
at most one after normalization. The resulting full density is bounded
by the distinguished marginal density. In probability units this restores
the factor 2 raised to the number of records outside that block.

`project_score` then integrates the domination against the full projected
law. Use reciprocal product masses for a and b and the restriction map
for f. This gives the full collision bound from the distinguished one.
These lemmas do not construct a sign assignment or check its legality.

Run `bash path/to/check.sh` from the pinned Lake project to check all
theorem dependency reports against the standard Lean axioms.
