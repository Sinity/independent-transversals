# Sampling independent transversals in a prescribed order

The paper with this title is now part of [*Pointwise bounds for random independent transversals*](../../paper/pointwise.pdf), Sections 3 and 5.

Run `python3 -I check.py` here with Python 3.10 or later. No solver or external packages are used.

* The first check examines all 439 labelled triangle-free graphs on one to five vertices. It tests covers of size at most two and checks the conditional price inequality on all 1,440 choices of labelled pentagon, independent last set and earlier selection. It also constructs the prescribed prefix law, verifies its projections and the failure probability 5/8.
* `wire.py` checks the explicit rational laws in `family.json`, with consecutive labels grouped in fours, and the precise graphs after deleting rows or inserting a fresh row. An additional refutation uses integer label prices. The uniform marginals fix their expected sum. Working backwards, any step with cap one half earns at most the average of the two best viable continuations. A prefix with fewer than two viable choices cannot occur. Average over the four equally likely first labels. The resulting bound falls short of the required sum, or a required first label is impossible.
* `check_wire.py` treats the square-rule base. Its new row 12–15 comes between 4–7 and 8–11. The source pair is 5,6. The program checks the support identity and positive deletion and fresh-row witnesses.
* `chain.py` builds the split chain for two through seven rows and checks all projections and proper first blocks for its law. Uniqueness and the general induction are proved in the [paper](../../paper/ordered-laws.pdf).

The [Lean supplement](../../lean-energy/OrderedLaws/) checks the two-row boundary only. Text CC BY 4.0, code Apache 2.0.
