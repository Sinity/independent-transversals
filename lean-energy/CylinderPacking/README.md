# Arithmetic of the cover bound

For Section 6 of [*Pointwise bounds for random independent transversals*](../../paper/pointwise.pdf).

Run `bash lean-energy/CylinderPacking/check.sh` from the repository root with Lean 4.37.1 and the pinned Lake environment. The file imports only Std. The script compiles in a fresh directory and audits the named declarations.

* `Peel.lower` sums charges on pairs of slices, assuming each pair satisfies the two restriction inequalities and the old integer optimum is at most twice the new singleton cost.
* `Peel.amplify` takes the initial cost 32, the trivial upper bounds, and the two-pair decompositions with those inequalities at every step. It proves that after h steps the cost is 31 times 2^h plus 2^h.

The combinatorial interpretation of the slices, packing construction, census, exceptional examples and product theorem are outside this formalization.
