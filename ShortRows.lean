module

public import ShortRows.Main

@[expose] public section

/-!
# Short rows

`R` is the finite set of rows, `L r` the finite set of labels of row `r`, and `G` a graph on all
labels. Edges inside a row play no role. The number of rows is `n = Fintype.card R`. The rows may
have fewer than `2 * d` labels, if not too many labels are missing in all.
-/

namespace ShortRows

/-- **Short rows.** Every label has at most `d` neighbours in the other rows. If the rows have at
most `2 * d` labels each and at least `2 * d * (n - 1) + k` in all, then there are at least
`k * d ^ (n - 1) / 14000 ^ n` independent transversals. -/
theorem short_rows {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} [∀ r, Finite (L r)]
    (d k : ℕ) (size : ∀ r, Nat.card (L r) ≤ 2 * d)
    (total : 2 * d * (Fintype.card R - 1) + k ≤ ∑ r, Nat.card (L r))
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    k * d ^ (Fintype.card R - 1) ≤ 14000 ^ Fintype.card R *
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  mul_pow_le_count d k size total G degree

/-- If every row has `2 * d` labels, and every label has at most `d` neighbours in the other rows,
then every label lies in at least `(d / 14000) ^ (n - 1)` independent transversals. -/
theorem through_every_label {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Finite (L r)]
    (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) (v : Σ r, L r) :
    d ^ (Fintype.card R - 1) ≤ 14000 ^ (Fintype.card R - 1) *
      {x : ∀ r, L r | x v.1 = v.2 ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  pow_le_count_through d size G degree v

end ShortRows
