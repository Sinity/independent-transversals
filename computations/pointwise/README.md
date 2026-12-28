# Checks for thin links

These programs belong to Section 2 of [*Pointwise bounds for random independent transversals*](../../paper/pointwise.pdf). They need Python 3.10 or later and no packages. Run them in this folder.

| Command | What it checks | Time |
| --- | --- | --- |
| `python3 -I limits.py` | The bounds for the constants of the limit process, exactly, for all sizes. Also exactly: the small systems without a flat law in the remark on limits. The last part shows the speed of convergence in floating point | 6 s |
| `python3 -I lemma.py` | Tests of the local lemma for functions (Lemma 2.4) and of the reduction from blocks to rows (Theorem 2.2) on small random examples | 20 s |

The programs for the other sections are in [`ordered-laws`](../ordered-laws/), [`row-orders`](../row-orders/) and [`cylinder-packing`](../cylinder-packing/).

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
