# Eight rows with arbitrary branching

Theorem 1.7 of [*Counting independent transversals: maximum degree two, or at most eight rows*](../../../paper/degree-two-or-seven-rows.pdf) gives a sharp bound for eight finite rows. Each row has nonnegative weights of sum one. If every label has neighbours of total weight at most 1/2 outside its row, independent draws avoid all conflicts with probability *p* ≥ 1/128. Equality holds exactly when the positive support forms a weighted ring, ignoring edges within rows. Uniform weights on 2*d* labels give at least 2*d*⁸ choices when every cross-row degree is at most *d*, for every integer *d* ≥ 1.

## Replay the finite check

Keep [eight.json.gz](eight.json.gz), [check.py](check.py) and [verify.cpp](verify.cpp) together. In this directory run

```sh
python3 -IB check.py > actual.txt && diff -u expected.txt actual.txt
```

Success requires exit status zero and an exact match to [expected.txt](expected.txt), including the compressed file's SHA-256, three mark counts, row-identity count, sign counts, minimum, saturation and denominator. For a direct run use `python3 -IB check.py` and compare the four lines. The checker asserts signs and coverage, but only prints some of the values needed for the numerical remainder.

Use Python 3 (standard library) and GNU g++ with C++20 and signed `__int128`. Tested on Linux x86-64 with Python 3.12.14 and g++ 14.2.0. Compilation takes place in a temporary directory that must permit execution. Use the Python entry point with assertions enabled in C++. The C++ input assumes Python's range checks. No optimizer, downloaded tables, Lean installation or other files from this repository are needed.

## What the calculation proves

Sections 11.5–11.6 give the expansion and proof. The data are integers in units of *p* − 1/128, with common denominator 135107988821114880. Each mark contributes σ = 1 − 2*m*, twice the slack of Section 7. A pattern specifies the row partition and **all** conflicts. We use one representative averaged over row placements, with independent draws even for repeated rows.

* A `slack` entry contains a pair code, a sorted list of marked slot indices (repetitions allowed) and a positive numerator. A `row` entry contains a seven-slot code, an existing row index and a signed numerator multiplying the difference between that row and the fresh option. These differences vanish in expectation.
* Indices start at zero. Number rows by first appearance. In pair order 01, 02, 12, 03, 13, 23, … the digits 2, 1, 0 denote same row, conflict, and different rows without conflict, respectively.
* Preserve the stored order. Remove the largest mark first. After extending five slots to six, transport the two remaining marks by `Label`, sort them again and consume the larger index. The checker verifies the order on direct six-slot inputs. Changing this convention can change the residuals with the given row multipliers.
* The verifier generates all classes afresh. Among 1,635,444 eight-slot classes it checks zero on every ring pattern and strict positivity everywhere else. The one-row term has positive coefficient. The paper deduces the inequality, quantitative remainder and equality characterization from this calculation.

This is a written, computer-assisted proof. The [Lean proof of Theorem 1.7](../../../lean-few-rows/Eight.md) has a certificate of its own and does not depend on this check. It does not give the quantitative remainder. The script that writes its data uses the numbering of patterns in `verify.cpp`. The [four-to-seven-row proofs](../../../lean-few-rows/) and the [formal obstruction and half-row matching identity](../../../lean-three-marked-rows/) have separate scopes. The [9,240-term identity](../../eight-rows-identity/) gives the separate gain 3*U*/7 under its own branching restrictions.

Under Sinity's direction, OpenAI Codex carried out the eight-row research, including the one-step expansion and normalization, and wrote the proof, programs and text. Separate OpenAI Codex reviews checked the argument and compared every residual by an independent implementation. No human mathematical review is claimed. See the [paper](../../../paper/degree-two-or-seven-rows.tex) for prior work and credits, and [NOTICE](../../../NOTICE) for licensing.
