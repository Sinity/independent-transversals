module

public import OneFreeRow.Main
public import OneFreeRow.TwoLabels

@[expose] public section

/-!
# One free row

`R` is the finite set of rows, `L r` the set of labels of row `r`, and `G` a graph on all labels.
Edges inside a row play no role. For the rows `r ≠ r₀` we keep a set `𝒮` of disjoint sets of labels,
the *current rows*.

`Contracts E d 𝒮 𝒮'` is one contraction: two current rows `A` and `B` contain sets `L ⊆ A` and
`L' ⊆ B` of `d` labels each, every label of `L` is linked to every label of `L'`, and `𝒮'` arises
from `𝒮` by replacing `A` and `B` by the single current row `(A \ L) ∪ (B \ L')`. In
`rowGraph E 𝒮` two current rows are joined if some label of one is linked to some label of the
other.
-/

namespace OneFreeRow

/-- The labels `u` and `v` are adjacent and lie in different rows. -/
def Linked {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : Prop :=
  u.1 ≠ v.1 ∧ G.Adj u v

/-- **One free row.** Every row has `2 * d` labels, and every label has at most `d` neighbours in
the other rows. The row `r₀` may be linked to all others in any way. If contracting complete links
between the other rows leads to rows whose graph has only components that have at most three rows or
are trees, then there are at least `2 * d ^ n` independent transversals. -/
theorem one_free_row {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | Linked G v u}.ncard ≤ d) (r₀ : R)
    (𝒮 : Set (Set (Σ r, L r)))
    (contractions : Relation.ReflTransGen (Contracts (Linked G) d)
      {A | ∃ r ≠ r₀, A = {v : Σ r, L r | v.1 = r}} 𝒮)
    (components : ∀ C : (rowGraph (Linked G) 𝒮).ConnectedComponent,
      C.supp.ncard ≤ 3 ∨ ((rowGraph (Linked G) 𝒮).induce C.supp).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  have h : {A | ∃ r ≠ r₀, A = {v : Σ r, L r | v.1 = r}}
      = (fun r ↦ {v : Σ r, L r | v.1 = r}) '' {r₀}ᶜ := by
    ext A
    exact ⟨fun ⟨r, hr, hA⟩ ↦ ⟨r, hr, hA.symm⟩, fun ⟨r, hr, hA⟩ ↦ ⟨r, hr, hA.symm⟩⟩
  rw [h] at contractions
  exact two_mul_pow_le_of_contracts d size G degree r₀ contractions components

/-- **Two labels.** There are at most four rows, every row has `2 * d` labels, and every label has
at most `d` neighbours in the other rows. For labels `x` and `y` in different rows, let `N` and `N'`
be the numbers of independent transversals through `x` and through `y`. Then
`d ^ (2 * n - 2) ≤ N * N'` and `2 * d ^ (n - 1) ≤ N + N'`. -/
theorem two_labels {R : Type*} [Fintype R] (rows : Fintype.card R ≤ 4) {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | Linked G v u}.ncard ≤ d) {i j : R} (hij : i ≠ j) (x : L i) (y : L j) :
    d ^ (2 * Fintype.card R - 2) ≤
      {z : ∀ r, L r | z i = x ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard
        * {z : ∀ r, L r | z j = y ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard ∧
    2 * d ^ (Fintype.card R - 1) ≤
      {z : ∀ r, L r | z i = x ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard
        + {z : ∀ r, L r | z j = y ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard :=
  pow_le_mul_and_two_mul_pow_le_add d rows size G degree hij x y

end OneFreeRow
