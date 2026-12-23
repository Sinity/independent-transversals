module

public import NoOverlap.Main

@[expose] public section

/-!
# Labels whose neighbours in different rows are adjacent

`R` is the finite set of rows, `L r` the set of the `2 * d` labels of row `r`, and `G` a graph on
all labels. Edges inside a row play no role. The equality case is not treated.
-/

open Classical
namespace NoOverlap

/-- **Neighbours in different rows are adjacent.** Every row has `2 * d` labels, and every label has
at most `d` neighbours in other rows. If any two neighbours of a label that lie in different rows,
and not in the row of that label, are adjacent, then there are at least `2 * d ^ n` independent
transversals. -/
theorem no_overlap {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (closed : ∀ u v w : Σ r, L r, u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 ≠ w.1 → G.Adj v u → G.Adj v w →
      G.Adj u w) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  count_bound G d rows degree closed

end NoOverlap
