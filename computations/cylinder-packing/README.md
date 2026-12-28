# Packing and covering independent transversals by cylinders

The paper with this title is now part of [*Pointwise bounds for random independent transversals*](../../paper/pointwise.pdf), Section 6. The section numbers below are those of the [earlier paper](../../paper/cylinder-packing.pdf).

From this directory use Python 3.10 or later. The checks use only the standard library, with assertions enabled.

* `python3 -I verify.py` independently checks the three examples in Section 2 of the [paper](../../paper/cylinder-packing.pdf). It needs no data files. For the two exceptions it tests even the necessary condition of covering the unpacked words by tight cylinders disjoint on the packing. It prints a small incompatible set of requirements.
* `python3 -I check.py` checks the census, prints the edge-minimal obstructions including padded types and runs the two integer-cover searches. The 7 and 8 nodes quoted in the paper refer to this last search in `gap.py`.
* `python3 -I count.py` gives an independent labelled count by stub pairing. Inclusion–exclusion removes double edges, which must be vertex-disjoint. For each chosen pair of degree-two vertices two matchings of their stubs create a double edge. Divide by two per degree-two vertex to forget stub order.

## Data and proof boundary

Each P or C in a code starts a path or cycle of row numbers. Name each occurrence with the next label in that row. The bank in `graphs.txt` has 47,538 maximal types on one to four rows. The program `coverage.py` checks their orbit sizes and computes the required total by degree recurrence. The pairing game in `audit.py` certifies full packings wherever no explicit set is given.

`sets.jsonl` gives a code and packed word IDs. The deficient maximal types have covers in `dual.jsonl`. A cover gives the code, denominator, cost numerator, and two lists of ID and coefficient-numerator pairs, for proper cylinders and full words. In `front.jsonl` each record pairs a packing with its cover or null for a full packing. The program `descend.py` generates every single-edge deletion up to isomorphism. The verifier checks exact equality of the reached nonmaximal set and the supplied set of 25,756 types.

All IDs start at zero. Proper cylinders are grouped by subset size then lexicographic row subset. Within a group the first specified row is the least significant digit in base four. For full word IDs the first row is the most significant digit. The checker enumerates all incidences and uses integer arithmetic. No optimizer output other than the explicit witnesses is trusted.

The product and extension arguments are written proofs. The [Lean supplement](../../lean-energy/CylinderPacking/) checks the arithmetic of the integral-cover extension given the slice bounds. Text CC BY 4.0, code Apache 2.0.
