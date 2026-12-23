module

public import NestedHalves.FewRows
public import NestedHalves.Main

@[expose] public section

/-!
# Rows with nested halves

`R` is the finite set of rows, `L r` the set of labels of row `r`, and `G` a graph on all labels.
Edges inside a row play no role. All but at most seven rows split into two halves with nested
neighbourhoods. The bound for the other rows comes from the package `FewRows`.
-/

namespace NestedHalves

/-- **Nested halves.** Every row has `2 * d` labels, and every label has at most `d` neighbours in
the other rows. All rows except the at most seven rows in `K` split into two halves, `A r` and its
complement, of `d` labels each, so that for two labels in the same half the neighbours of one in
other rows are among those of the other. Then there are at least `2 * d ^ n` independent
transversals. -/
theorem nested_halves {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (d : ℕ) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (K : Finset R) (few : K.card ≤ 7) (A : ∀ r, Set (L r)) (half : ∀ r ∉ K, (A r).ncard = d)
    (nested : ∀ r ∉ K, ∀ a b : L r, (a ∈ A r ↔ b ∈ A r) →
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  count_bound (by norm_num) (fun _ => rowBound_of_le_seven) G d rows
    degree K few A half nested

end NestedHalves
