# A five-row ring with a gap

Run `python3 -I crack.py` with assertions enabled. Use 24 vertices in each row, degree at most 12 and θ = 4. In cyclic order, group 1 of each row conflicts with group 0 of its successor. Both groups have size 12, except in one row where each has size 11 and the two remaining vertices are free.

Choose a word of groups and then choose vertices uniformly and independently within those groups. Each row where both words use the same group of size m contributes a factor 1 + 3/m to the expected kernel. The other rows contribute 1. The uniform law on transversals weights each word by the product of its group sizes.

The program prints the seven word probabilities of a different law. It checks in rational arithmetic that these probabilities are positive, sum to one and give the same potential against every word. By symmetry this also holds against each individual transversal. The kernel is positive semidefinite by expanding the product as a nonnegative sum of agreement matrices. For any competing law the cross term of its difference from the given law vanishes, and the quadratic term is nonnegative. Thus the printed minimum is global.

Relative to the ring value, the uniform law lies between 1.04036740 and 1.04036741. The minimum lies between 0.98657826777 and 0.98657826778. This disproves only the uniform-law version.

The program is licensed under Apache 2.0 and this note under CC BY 4.0. AI systems developed and checked this example under Sinity’s direction.
