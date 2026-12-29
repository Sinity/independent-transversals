# Programs for "Two inequalities for counting independent transversals"

The paper with this title is now part of [*An inequality for deleting one row*](../../paper/deleted-rows.pdf). The numbers of theorems and sections below are those of the earlier paper.

Paper: [`paper/two-inequalities.pdf`](../../paper/two-inequalities.pdf). A *system* has rows of labels with masses, of sum 2 in every row; the labels in conflict with one label have total mass at most 1. *Z* is the weighted count of choices without a conflict, *Z<sub>r</sub>* the same without row *r*. The paper asks whether the sum of *Z*/*Z<sub>r</sub>* is always at least 2 and the sum of 1/*Z<sub>r</sub>* at most 1, and studies an inequality (6.7) with one more label in every row.

**No theorem of the paper rests on these programs.** One statement in Section 7 does: (6.7) for three rows.

| Program | What it does | Time |
|---|---|---|
| `three_rows.py`, `second_check.py` | (6.7) for three rows: a polynomial has only positive coefficients on three simplices. Two separate programs, in exact fractions. | seconds |
| `check_formulas.py` | The figures and examples, and tests of the theorems and formulas on about 900 small random systems, in exact fractions. | 10 seconds |
| `tests.py` | (6.7) for a collection of 19 systems and for 300 random systems in which every label has all its partners in one row, in exact fractions. | a few minutes |
| `search.cpp` | Searches for the least value of (6.7), and of the two inequalities, by random changes, in floating point. | as given |
| `tree.py` | Statement (i) of Section 7 is false for a tree of 1002 rows, in exact fractions. The tree is in [`exactly-one-conflict`](../exactly-one-conflict/). | a second |

`systems.py` has what the tests share: it lists all choices of a system. The Python programs need Python 3.10 or later and nothing else, for example

```sh
python3 computations/two-inequalities/check_formulas.py
```

The search needs a C++17 compiler:

```sh
cd computations/two-inequalities
g++ -O2 -std=c++17 -o search search.cpp
./search sharp 4 3 0.0001 3 20 1
```

This runs for 20 seconds on systems with 4 rows and 3 labels in a row, with the masses of the additional labels between 0.0001 and 3. The first line of the output has the least value of (6.7) found, divided by the sum of (*z<sub>r</sub>*² + 4*z<sub>r</sub>*)*Z<sub>r</sub>*.

## Results

Each run of `search.cpp` took 20 seconds with seed 1.

(6.7), least value found relative to the sum above, with free labels between 0.0001 and 3 (0.0001 and 0.05 for 3 rows with 4 labels, 0.3 for 3 rows with 6 labels, 0.5 for 6 rows with 3 labels):

| Rows | Labels in a row | Least value |
|---|---|---|
| 3 | 2, 4, 6 | 2 · 10⁻⁷, 4 · 10⁻⁷, 2 · 10⁻⁶ |
| 4 | 2, 3, 4 | 0.00007, 0.002, 0.002 |
| 5 | 2, 3 | 0.012, 0.015 |
| 6 | 2, 3 | 0.016, 0.046 |

It is 0 for a ring with equal free labels. The other two searches, `second` for the second inequality and `sum` for statement (i), ran on 4 rows with 2 and 4 labels, 5 rows with 2 and 3 labels, and 6 and 7 rows with 2 labels. The least value was 0 up to rounding, except 0.043 for `sum` with 7 rows; it is 0 for a ring. No value was negative beyond rounding.

Such searches are weak evidence for systems with many rows. Statement (i) passes them too, and `tree.py` shows that it is false.
