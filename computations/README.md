# Computer-assisted parts

The result of `degree-two/` is also proved in Lean, without these programs, and so is
the result of `few-rows/` (in `lean-few-rows/`), the bounds of `union/` for four
and five rows (in `lean-union/`), Theorem 6.2, the main use of `three-rows/`, and the bound
of `sets-of-rows/` for four clear rows (in `lean-clear-sets/`). For `weighted-switches/` there is
a Lean proof with a larger graph in `lean-weighted-switches/`. The other
results are not verified in Lean. The checks are exact; only the
programs for Section 12 in `sets-of-rows/notes/` use floating-point numbers. The written argument for each is in the `README.md` of its directory or, for `three-rows/`,
`deleting-a-row/`, `exactly-one-conflict/`, `two-inequalities/`, `union/` and `sets-of-rows/`, in the papers.

| Directory | Result | Command (from the repository root) |
|---|---|---|
| [`energy-transversals/`](energy-transversals/) | (*d*/6.455)<sup>*n*</sup>, finite-degree bounds and a five-row energy minimum | `python3 -I computations/energy-transversals/constants.py` and `python3 -I computations/energy-transversals/example/crack.py` |
| `degree-two/` | Maximum degree two, all *n*: at least 2<sup>*n*+1</sup>, equality only for rings | `python3 -I -B computations/degree-two/verify-degree-two.py` |
| `few-rows/` | Four to seven rows, every *d*: at least 2*d*<sup>*n*</sup>, equality only for the ring (Theorem 9.1 of the paper) | in `computations/few-rows`: `gunzip -k full_7.json.gz`, then `python3 symbolic.py 7` and `python3 equality.py 7` (NumPy); independently `python3 second_check.py full_7.json` |
| `eight-rows/` | Maximum degree two, *n* ≤ 8, an independent proof | `python3 computations/eight-rows/run.py` |
| `three-rows/` | The inequality behind Lemma 6.3(a) (Appendix A.2 of the paper): one identity with 49 terms, all of whose coefficients are nonnegative, checked in exact fractions by two separate programs | `python3 computations/three-rows/check.py` and `python3 computations/three-rows/second_check.py` |
| `deleting-a-row/` | A graph with *d* = 3, *n* = 7 whose seventh row cannot be deleted (Section 11 of the paper) | `python3 computations/deleting-a-row/graphb.py` |
| `weighted-switches/` | The inequality H2 between weighted counts of switches is false: a tree of 975 rows with *d* = 5. Also proved in Lean, with a larger graph, in `lean-weighted-switches/` | `python3 computations/weighted-switches/check.py` |
| `exactly-one-conflict/` | Two trees of rows, with 1002 and 360 rows, in which exactly one conflict is too likely (Section 12 of `paper/clear-rows.pdf`); the first refutes the inequality (D) there | `python3 computations/exactly-one-conflict/check.py` |
| `union/` | Union condition, four and five rows: a stronger inequality for all conflict graphs (Theorem 3.2 of `paper/union-transversals.pdf`; the bounds in Theorem 1.2 are also proved in Lean, in `lean-union/`), and tests of the written proofs of that paper | in `computations/union`: `python3 four_rows_short_check.py four_rows_short_certificate.json` and `python3 five_rows_short_check.py five_rows_short_certificate.json` |
| `one-label/` | Tests of the last part of Section 9 of `paper/independent-transversals.pdf` on random systems; no proof uses them | see `computations/one-label/README.md` |
| `special-classes/` | Tests of the statements and proof steps of `paper/special-classes.pdf` on random systems; no proof uses them | see `computations/special-classes/README.md` |
| `partial-transversals/` | The numerical statements in `paper/partial-transversals.pdf`, in exact arithmetic; the proofs depend on `constants.py` and `same_size.py`. Also tests on small cases | `python3 computations/partial-transversals/constants.py`, `python3 computations/partial-transversals/same_size.py`, `python3 computations/partial-transversals/small_cases.py` |
| [`partial-counts/`](partial-counts/) | The numerical statements in `paper/partial-counts.pdf`, in exact arithmetic, and the two certificates for six parts; the proofs depend on `certificate.py`, `six.py` and `six_certificate.py`. Also tests on small systems | `python3 computations/partial-counts/certificate.py` and `python3 computations/partial-counts/six_certificate.py` |
| [`soft-ring/`](soft-ring/) | The integration in the proof of the ring bound for soft conflicts up to 18/25, and for all strengths with empty rows of positive weight (Theorem 5), in exact interval arithmetic, and the graph in Theorem 3 of `paper/soft-ring.pdf`; the proofs depend on both. Also tests on small systems | `python3 -I computations/soft-ring/soft_certificate.py` and `python3 -I computations/soft-ring/reversal.py` |
| `more-transversals/` | All numbers in the proofs of (*d*/7.629)<sup>*n*</sup> and *F*(*d*)<sup>*n*</sup> (`paper/more-transversals.pdf`), in exact arithmetic; the proofs depend on them. Also tests on small cases | `python3 computations/more-transversals/constants.py`, `python3 computations/more-transversals/small_cases.py` |
| `local-lemma/` | `constants.py` has the numbers in the proof of (*d*/9)<sup>*n*</sup> (Appendix A of `paper/local-lemma.pdf`), in exact arithmetic; the proof depends on them. The other programs are for tables and small cases (Sections 2, 5, 6, 7 and 9) | `python3 computations/local-lemma/constants.py`; for the others see `computations/local-lemma/README.md` |
| `two-inequalities/` | (6.7) for three rows (Section 7 of `paper/two-inequalities.pdf`), checked in exact fractions by two separate programs; tests and searches for that paper. No theorem uses them | `python3 computations/two-inequalities/three_rows.py` and `python3 computations/two-inequalities/second_check.py`; the others are in `computations/two-inequalities/README.md` |
| [`four-rows/`](four-rows/) | The table of graphs on four labels and Example 1.3 of `paper/four-rows.pdf`, and tests of its proof steps on random systems | `python3 computations/four-rows/check.py` |
| [`cacti/`](cacti/) | The finite range *b* < 128 in the proof of Theorem 1.1 of `paper/cacti-and-subdivisions.pdf`; the proof depends on it. Also tests of the lemmas on random systems | `python3 computations/cacti/bounds.py` and `python3 computations/cacti/tests.py` |
| [`star-cut/`](star-cut/) | The numbers in Table 1 and Corollary 1.2 of `paper/star-cut.pdf`, with rational bounds for the exponential function | `python3 computations/star-cut/check.py` |
| [`three-marked-rows/`](three-marked-rows/) | The 114 patterns behind Lemma 2.1 of `paper/three-marked-rows.pdf`, and its identity with 19 terms on all 75 half-row matchings with eight rows | `python3 computations/three-marked-rows/profiles.py` and `python3 computations/three-marked-rows/identity.py` |
| `sets-of-rows/` | Four clear rows (Theorem 5.5 of `paper/clear-rows.pdf`, also proved in Lean, in `lean-clear-sets/`): the certificates for 6 ≤ *n* ≤ 27, checked by two separate programs, and the one for *n* ≥ 28; in `notes/` a written proof for large *n*, tests, and the numerical computations of Section 12; in `k-rows/` a check of all graphs on four and five vertices for Theorem 13.1, which is not in Lean, and tests of Section 13 | in `computations/sets-of-rows/certificates`: `python3 check_quadruples_small.py quadruples_6.json quadruples_7.json quadruples_8.json quadruples_9.json quadruples_10_27.json`, the same with `check_quadruples_second.py`, and `python3 check_quadruples.py quadruples_28.json`; for the slopes `python3 check_slopes.py quadruples_6.json slopes_6.json`, and so on for the other four pairs of files |

`degree-two/`, `three-rows/`, `weighted-switches/`, `exactly-one-conflict/`, `four-rows/`, `cacti/`, `star-cut/`, `three-marked-rows/`, `two-inequalities/` (its search also a C++17 compiler), `sets-of-rows/certificates/` and the two commands for `union/` need only the Python 3.10+ standard library, `deleting-a-row/`
and `few-rows/` also NumPy, and `eight-rows/` a C++20 compiler. The search for the certificates in
`few-rows/search/` needs NumPy and SciPy. Some tests in `union/tests/` need NumPy, SciPy, a C++20
compiler or the SAT solver CaDiCaL. The two C++ programs in `sets-of-rows/notes/` need GCC or Clang with
libstdc++.
