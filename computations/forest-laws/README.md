# Expanding a graph exactly at a shared row

These programs belong to [*Projection laws on weighted row forests*](../../paper/forest-laws.pdf). That paper is now part of [*One law for every projection of an independent transversal*](../../paper/one-law.pdf), which has a new proof that needs no computer. The numbers below are those of the earlier paper.

Use a finite positive probability measure on each row. A label's total forbidden probability is at most 1/2. All costs use the paper's mass-two normalization, so the empty cost is one and each nonempty target is 1/2.

## A forest as one operation

A weighted forest needs one coupling per edge. There is no search over projected subsets. Use Section 2 of [the paper](../../paper/forest-laws.pdf) to solve the two-row equations. In the singular case pick any connected component of the bipartite conflict link on which all labels are saturated. Take both potentials proportional to its indicators and put c=0. The probabilities on its two sides are equal by counting forbidden pairs. In the absence of such a component the substochastic matrix has a deficient row reachable from every state, so some power has all row sums strictly below one. This justifies the nonsingular solve in [stitch.py](stitch.py). All input and output arithmetic is rational.

One can add a path P–X–Y, or a whole tree, at one vertex of an existing forest. Check the combined loads. Reuse the old couplings and solve just the new edges, in either orientation, sampling independently down the tree. Theorem 1 guarantees every projection of the new law. The proof permits independent choices of additive coupling on each link. It needs no enumeration of hidden vertices and preserves the chosen Markov law on the old forest. One cannot silently substitute an arbitrary old law here.

Run from this directory with a standard Python 3.10+ interpreter.

```sh
python3 -IB stitch.py example.json --law --mask 0 3 5
python3 -IB stitch.py example.json --all
python3 -IB expand.py triangle.json example.json --exact
```

Rows in the input are lists of positive relative masses. Integers and strings such as "2/7" are accepted. Each list is normalized separately. A link [i,j,B] has a list B of forbidden pairs [a,b], all indices zero based. Use one link per unordered pair of rows. The compact law consists of normalized row probabilities and edge density tables. Multiply those factors at a word for its probability. The flag --all is an optional exponential check. One mask uses postorder matrix contractions of two replicas, with one agreement factor 1/(2ν(x)) at each recorded label. In particular a long path needs no enumeration of its words.

## The exact fixed-law criterion

Let two legal laws share just one row P with probability law π. There are no other cross-conflicts. Given P sample the two sides independently. For a mask S on the first side excluding P define

    A_S(p,p') = 2^(−|S|) ∫ a_S(p,z) a_S(p',z) dν_S(z),

where a_S is the conditional density given P. Define B_T similarly on the second side. Both empty kernels are identically one. For each S,T the exact two tests are

    P hidden       ∫ A_S(p,p') B_T(p,p') dπ(p)dπ(p') ≤ 1/2,
    P recorded     ∫ A_S(p,p) B_T(p,p) dπ(p) ≤ 1.

Skip the hidden test for S=T=∅. These inequalities are necessary and sufficient **for this particular join**. The first is obtained by expanding the square of the mixture over the hidden label. Recording P forces p=p', and its agreement factor cancels one factor of π and contributes 1/2. These are all the masks. If the first law passes, T empty needs no further checks. This is the rule implemented by pair_cost and the fallback in [expand.py](expand.py). A failure returns a mask and its exact collision. It says nothing about alternative laws.

For a fixed two-row attachment, T ranges over X, Y and XY. Its joint conditional density given P=p is f_PX(p,x) f_XY(x,y). Integrate out either omitted coordinate. The formulas above thus give just three pairs of inequalities per old S for a simultaneous extension, even if the old graph has cycles.

## A cheaper sufficient test with a sharp threshold for profile information

When the second side is any rooted forest, let l(p) be the load of the new edges at P. Write Z_S(p)=A_S(p,p). For every S ask whether

    max ∫ W Z_S dπ ≤ 1,       0≤W≤φ(l),  ∫W dπ≤1.                      (9)

The maximum is exact. Sort p by decreasing Z_S. Fill capacities π(p)φ(l(p)) in order up to total one, using a fractional last value if needed. Moving any positive amount from a lower value to an available higher one can only raise the objective. This proves sharpness over the entire stated profile class. For example π=(1/2,1/3,1/6), l=(1/2,1/4,0), Z=(5/4,3/4,3/4) give optimizer (4/3,1,0) and value 13/12.

To see sufficiency, the diagonal of B_T is admissible for l by the branch argument in Section 3. Thus (9) pays the recorded test. For a nonempty S the hidden test follows by bounding B_T by a convex mixture of J and D(W)/2 as in that proof. Against the Gram kernel A_S the J term passes by the old law and the diagonal term by (9). For empty S and nonempty T the hidden test is the forest theorem itself. No assumption of realizability for every W in (9) is made. Failure of (9) triggers the exact test.

The exterior supplied to expand.py uses row 0 as P and the same row and link format, with an additional list "law" of [word,positive weight] entries. The attached tree uses its own row 0 as P. The program checks legality, old masks, matching probabilities and the combined load, and returns a decision for the product of the supplied exterior law and the conditional tree law. A passing profile test saves all new-mask enumeration unless --exact is supplied. [triangle.json](triangle.json) uses the fair two-colour law on a row triangle. The six-row [example](example.json) attaches at its first row. The profile test gives one and all 4×31 exact joins pass, yielding an eight-row cyclic example.
