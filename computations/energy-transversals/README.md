# Minimizing agreements between independent transversals

The paper with this title is now part of [*Independent transversals with few agreements*](../../paper/few-agreements.pdf). The numbers of theorems and sections below are those of the earlier paper.

From this directory run both files with Python 3 and assertions enabled.

~~~sh
python3 -I constants.py
python3 -I example/crack.py
~~~

[The paper](../../paper/energy-transversals.pdf) gives the analytic inequalities. The first program integrates them with rational logarithm bounds. It checks the denominator 6.455, the eight finite-degree entries and the coefficient 8 in the energy estimate. It takes the palette constants and the earlier estimates as inputs from [More independent transversals](https://github.com/Sinity/independent-transversals/tree/346bf085c180fbdbddf1f5f00bb19a339c31227e/computations/more-transversals). The second program certifies an [exact minimum](example/README.md) for a five-row example. Neither program checks the general combinatorial proofs.

Sinity, 2026. Code Apache 2.0, text CC BY 4.0. AI systems developed and checked these programs under Sinity's direction.
