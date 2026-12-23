module

public import RingExamples.Basic
public import RingExamples.Ring
public import RingExamples.RowSizes
public import RingExamples.DeletedEdge
public import RingExamples.Small

/-!
# Examples and consequences around the bound for independent transversals

| Statement                                                     | Theorem                |
|---------------------------------------------------------------|------------------------|
| The ring has `2 * d ^ n` independent transversals, every `d`  | `ring_count`           |
| It is regular of degree `d`                                   | `ring_degree`          |
| Each label is in `d ^ (n - 1)` of them                        | `ring_count_through`   |
| The reconfiguration graph has two components                  | `ring_reachable`       |
| One edge less gives `(n - 1) * d ^ (n - 2)` more              | `cutRing_count`        |
| Three graphs with 18, 40, 80                                  | `example₃`, `₄`, `₅`   |
| Rows of different sizes, from the bound for rows of size four | `larger_rows`          |
| Rows made of four classes                                     | `four_classes`         |

The last two take the bound for maximum degree two, `DegreeTwoBound`, as a hypothesis.
`DegreeTwo.larger_rows` and `DegreeTwo.four_classes` have no such hypothesis.
-/

#print axioms RingExamples.ring_count
#print axioms RingExamples.ring_degree
#print axioms RingExamples.ring_count_through
#print axioms RingExamples.ring_reachable
#print axioms RingExamples.cutRing_count
#print axioms RingExamples.example₃
#print axioms RingExamples.example₄
#print axioms RingExamples.example₅
#print axioms RingExamples.larger_rows
#print axioms RingExamples.four_classes
