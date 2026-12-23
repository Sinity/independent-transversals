module

public import DegreeTwo.Entropy.CoverFinal
public import DegreeTwo.Equality.Large
public import DegreeTwo.SimpleGraph

@[expose] public section

/-!
# The theorems for maximum degree two

For a graph on `n ≥ 1` rows of four labels in which every label has at most two neighbours:

* `bound`: there are at least `2 ^ (n + 1)` independent transversals;
* `sharp_iff_ring`: for `n ≥ 3` there are exactly `2 ^ (n + 1)` if and only if the graph is a ring;
* `gap`: for `n ≥ 3` every other graph has at least `(1 + 2 ^ (-13)) * 2 ^ (n + 1)`;
* `catalogue`: the same bound in the terms of the Left to Solve statement;
* `degreeTwoBound`: the same bound for simple graphs, counting only neighbours in other rows;
* `listColouring_lower`, `listColouring_gt`: the consequences for list colourings.
-/

namespace DegreeTwo
open OMA.S_independent_transversals_count_at_twice_maximum_degree

variable {R : Type} [Fintype R]

theorem mainBound : MainBound := Entropy.mainBound_of_finite Entropy.finiteChecks

/-- **The bound.** At least `2 ^ (n + 1)` independent transversals. -/
theorem bound [Nonempty R] (G : Graph R) : Bound G := mainBound _ Fintype.card_pos R G rfl

/-- **Equality.** With at least three rows the minimum is attained exactly by the rings. -/
theorem sharp_iff_ring (G : Graph R) (h3 : 3 ≤ Fintype.card R) : Sharp G ↔ Ring G :=
  sharp_iff_ring_of_large Entropy.largeStrict G h3

/-- **The gap above the ring.** With at least three rows, a graph other than a ring has at least
`(1 + 2 ^ (-13)) * 2 ^ (n + 1)` independent transversals. -/
theorem gap (G : Graph R) (h3 : 3 ≤ Fintype.card R) (hG : ¬ Ring G) :
    (2 ^ 13 + 1) * 2 ^ (Fintype.card R + 1) ≤ 2 ^ 13 * count G :=
  not_lt.mp fun h => hG (gapAt_of_large Entropy.largeStrict _ h3 R G rfl h)

/-- The Left to Solve statement at `d = 2`. -/
theorem catalogue (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n × Fin (2 * 2)))
    (hdeg : ∀ v, degree G v ≤ 2) : 2 * 2 ^ n ≤ transversalCount n 2 G :=
  catalogue_of_mainBound mainBound n hn G hdeg

/-- The bound for simple graphs whose vertices have at most two neighbours in the other rows. -/
theorem degreeTwoBound : RingExamples.DegreeTwoBound := degreeTwoBound_of_mainBound mainBound

/-- **List colourings.** With lists of four colours, each colour of a vertex in the lists of at most
two neighbours, there are at least `2 ^ (n + 1)` proper colourings. -/
theorem listColouring_lower {C : Type} [Nonempty R] (G : SimpleGraph R) (L : R → Finset C)
    (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) ≤ Nat.card (ListColouring G L) :=
  listColouring_bound G L mainBound h4 hd

/-- For at least three vertices there are more. -/
theorem listColouring_gt {C : Type} (G : SimpleGraph R) (L : R → Finset C)
    (h3 : 3 ≤ Fintype.card R) (h4 : ∀ v, (L v).card = 4)
    (hd : ∀ v, ∀ c ∈ L v, {w | G.Adj v w ∧ c ∈ L w}.ncard ≤ 2) :
    2 ^ (Fintype.card R + 1) < Nat.card (ListColouring G L) :=
  listColouring_strict G L mainBound (fun K hK => (sharp_iff_ring K h3).mp hK) h3 h4 hd

end DegreeTwo
