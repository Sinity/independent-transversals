module

public import DenseLinks.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TwinHalves.Deletion
import TwinHalves.Main

@[expose] public section

/-!
# Rows with a twin half

`R` is the finite set of rows, `L r` the set of labels of row `r`, and `G` a graph on all labels.
Edges inside a row play no role. A twin half of a row is a set of half of its labels that all have
the same neighbours in the other rows. Such rows can be deleted, and the weighted form of
`DenseLinks.dense_links` applies to the others.
-/

namespace TwinHalves

/-- **Rows with a twin half.** Every row has `2 * d` labels, and every label has at most `d`
neighbours in the other rows. For every row `r ∈ J`, the `d` labels in `A r` have the same
neighbours in the other rows, and no two of these halves are completely joined. `D` is a graph on
the rows outside `J`, whose edges are dense links: the least number of neighbours that a label of
one row has in the other, plus the same number with the roles exchanged, is at least `d`. If `D` has
at most two components, then there are at least `2 * d ^ n` independent transversals. -/
theorem twin_halves {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (J : Set R) (A : ∀ r, Set (L r)) (half : ∀ r ∈ J, (A r).ncard = d)
    (twins : ∀ r ∈ J, ∀ v ∈ A r, ∀ w ∈ A r, ∀ u : Σ r, L r, u.1 ≠ r →
      G.Adj ⟨r, v⟩ u → G.Adj ⟨r, w⟩ u)
    (apart : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∃ v ∈ A r, ∃ w ∈ A s, ¬ G.Adj ⟨r, v⟩ ⟨s, w⟩)
    (D : SimpleGraph ↥Jᶜ)
    (dense : ∀ r s : ↥Jᶜ, D.Adj r s → ∃ a b, d ≤ a + b ∧
      (∀ v, a ≤ {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) ∧
      ∀ u, b ≤ {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (components : Nat.card D.ConnectedComponent ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  DenseLinks.two_mul_pow_le_count_of_twins d size G degree J A half twins apart D dense components

/-- `twin_halves` when at most two rows lie outside `J`. -/
theorem twin_halves_all_but_two {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (J : Set R) (A : ∀ r, Set (L r)) (half : ∀ r ∈ J, (A r).ncard = d)
    (twins : ∀ r ∈ J, ∀ v ∈ A r, ∀ w ∈ A r, ∀ u : Σ r, L r, u.1 ≠ r →
      G.Adj ⟨r, v⟩ u → G.Adj ⟨r, w⟩ u)
    (apart : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∃ v ∈ A r, ∃ w ∈ A s, ¬ G.Adj ⟨r, v⟩ ⟨s, w⟩)
    (others : Jᶜ.ncard ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  twin_halves d size G degree J A half twins apart ⊥ (fun _ _ h ↦ h.elim)
    ((Nat.card_le_card_of_surjective _ Quot.mk_surjective).trans others)

end TwinHalves
