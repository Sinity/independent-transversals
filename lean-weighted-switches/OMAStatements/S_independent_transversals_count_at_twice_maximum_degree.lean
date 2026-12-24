module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

/-!
# Counting independent transversals at twice the maximum degree

Source: Conjecture 4 of Cames van Batenburg, Haxell, Kang and Wdowinski,
https://arxiv.org/html/2611.21966v1#Thmconj4, the counting form of Conjecture 3.1
of Buys, Kang and Ozeki, https://arxiv.org/html/2407.04367v1#S3.Thmthm1.

A graph of maximum degree `d` with `n` parts of size exactly `2 * d` is
conjectured to have at least `2 * d ^ n` independent transversals. Relabel the
vertices within each part by `Fin (2 * d)`. The first coordinate records the
part, so a choice of a second coordinate for each part represents a unique
transversal, and all transversals are represented this way.
-/

@[expose] public section

namespace OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- The degree of `v`, counted by filtering the finite vertex set. -/
noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

/-- The number of transversals that span no edges. -/
noncomputable def transversalCount (n d : ℕ)
    (G : SimpleGraph (Fin n × Fin (2 * d))) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin (2 * d) =>
    ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j))).card

/-- The conjectured sharp lower bound for nonempty partitions. -/
theorem main : ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, degree G v ≤ d) → (∃ v, degree G v = d) →
      2 * d ^ n ≤ transversalCount n d G := by
  sorry

end OMA.S_independent_transversals_count_at_twice_maximum_degree
