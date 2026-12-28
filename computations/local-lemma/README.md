# Programs for "Avoiding conflicts up to load one half"

The paper with this title is now part of [*Independent choices with load one half*](../../paper/half-load.pdf). The new paper has a better constant, 9.42 in place of 18, and does not need `constants.py`. The numbers of theorems and sections below are those of the earlier paper.

None of these computations is in Lean. The constants 18, *d*/9 and 2(*D* − 1)/9 in Theorems 1, 4, 7 and 8 depend on `constants.py`. The same theorems with 20, *d*/10 and (*D* − 1)/5, and Theorems 5 and 9, do not depend on any of the programs.

| Command | Part of the paper | Output | Time |
|---|---|---|---|
| `python3 constants.py` | the numbers in Appendix A, in rational interval arithmetic: the exponents of the stages, ν and the constant | `ALL CHECKS PASSED` | 1 s |
| `python3 section6.py` | the tables in Sections 2 and 6 (choices of edges in exact fractions), and the remark on 1000 rows after Proposition 2′ (floating point) | the printed numbers | 1 s |
| `g++ -O2 -std=c++17 lists.cpp -o lists`, then `./lists 5` | the least number of colourings for lists of four, Section 5; the argument is the number of vertices, 2 to 6 | `minimum 192` for 5, `minimum 448` for 6 | seconds up to 5; a few minutes for 6 |
| `gcc -O2 kernel_rank.c -o kernel_rank`, then `./kernel_rank 5 2 2 2 2 2 2 2 2 2 2` | the five spaces in Section 7 | `rank=1024 kernel=0` | seconds |
| `g++ -O2 -std=c++17 small_loads.cpp -o small_loads`, then `./small_loads 6 4 12 60000 1` | question 2 of Section 9: a random local search for a counterexample, with exact counts | no `COUNTEREXAMPLE` | seconds |

The arguments of `small_loads` are the number of variables, the number of values of each, the sum of the integer weights of the values, the number of steps, and a seed. The runs behind the sentence in the paper had 2 to 6 variables with 3 to 6 values. The least quotient of the probability per variable and the conjectured base was above 1 in all of them. The search is small and proves nothing.
