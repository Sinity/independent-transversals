# Exact checks for one law on cacti and on blocks

These programs belong to [*One law for every projection of an independent transversal*](../../paper/one-law.pdf). They need Python 3.10 or later and no packages. Run them in this folder.

| Command | What it checks | Time |
| --- | --- | --- |
| `python3 -I verify.py` | The certificate [`cactus.json.gz`](cactus.json.gz) for Proposition 6.6, the finite part of the theorem on cacti, in integers and fractions | 10 s |
| `python3 -I controls.py` | Tests of the checker: it rejects damaged certificates, and random cases are computed again in a direct way | 1 min |
| `python3 -I scalar.py` | Inequalities in one variable in the proofs of Lemmas 7.3 and 7.4 | 1 s |

[Lean](../../lean-one-law/) proves the finite part independently of `verify.py`.

Code Apache 2.0, text CC BY 4.0. See [NOTICE](../../NOTICE).
