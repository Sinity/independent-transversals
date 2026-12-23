module

public import DenseLinks.Basic
public import DenseLinks.TwoRows
public import DenseLinks.Merge
public import DenseLinks.Main
public import DenseLinks.WeightedMerge

@[expose] public section

/-!
# Rows joined by dense links: final statements

`R` is the finite nonempty set of rows, `L r` the set of labels of row `r`, and `G` a graph on all
labels. Every row has `2 * d` labels, and every label has at most `d` neighbours in the other rows.
Edges inside a row play no role.
-/

namespace DenseLinks

/-- **Dense links, general form.** `D` is any graph of dense links, and the edges between two
components of `D` run along the edges of a forest `T` on the components. -/
theorem dense_links_of_subgraph {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s → ∃ a b, d ≤ a + b ∧
      (∀ v, a ≤ {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) ∧
      ∀ u, b ≤ {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (T : SimpleGraph D.ConnectedComponent) (forest : T.IsAcyclic)
    (links : ∀ u v, G.Adj u v → D.connectedComponentMk u.1 ≠ D.connectedComponentMk v.1 →
      T.Adj (D.connectedComponentMk u.1) (D.connectedComponentMk v.1)) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  two_mul_pow_le_count d size G degree D
    (fun _ _ h ↦ ⟨h.ne, dense _ _ h⟩) T forest links

/-- **Dense links.** `D` joins two rows if the least numbers of neighbours of their labels in the
other row add up to at least `d`. If the components of `D`, joined whenever `G` has an edge between
them, form a forest, then there are at least `2 * d ^ n` independent transversals. -/
theorem dense_links {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s ↔ r ≠ s ∧
      d ≤ (⨅ v : L r, {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) +
        ⨅ u : L s, {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (forest : (SimpleGraph.fromRel fun c c' : D.ConnectedComponent ↦
      ∃ u v, D.connectedComponentMk u.1 = c ∧ D.connectedComponentMk v.1 = c' ∧
        G.Adj u v).IsAcyclic) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  dense_links_of_subgraph d size G degree D
    (fun r s h ↦ ⟨_, _, ((dense r s).mp h).2, fun v ↦ ciInf_le (OrderBot.bddBelow _) v,
      fun u ↦ ciInf_le (OrderBot.bddBelow _) u⟩)
    _ forest fun u v h hne ↦
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, .inl ⟨u, v, rfl, rfl, h⟩⟩

/-- The same bound if `D` has at most two components. -/
theorem dense_links_two_components {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (D : SimpleGraph R)
    (dense : ∀ r s, D.Adj r s ↔ r ≠ s ∧
      d ≤ (⨅ v : L r, {u : L s | G.Adj ⟨r, v⟩ ⟨s, u⟩}.ncard) +
        ⨅ u : L s, {v : L r | G.Adj ⟨s, u⟩ ⟨r, v⟩}.ncard)
    (components : Nat.card D.ConnectedComponent ≤ 2) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine dense_links d size G degree D dense fun v c hc ↦ ?_
  have h := hc.support_nodup.length_le_natCard
  rw [List.length_tail, SimpleGraph.Walk.length_support] at h
  have := hc.three_le_length
  lia

open scoped Classical in
/-- **Two rows.** If every element of two finite probability spaces is related to mass at least
`1 / 2` on the other side, some density supported on the relation has the right marginals, mean
square at most `2` and information at most `log 2`. -/
theorem two_rows {I J : Type*} [Fintype I] [Fintype J] (μ : I → ℝ) (ν : J → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1)
    (S : I → J → Prop) (rows : ∀ i, 1 / 2 ≤ ∑ j, if S i j then ν j else 0)
    (columns : ∀ j, 1 / 2 ≤ ∑ i, if S i j then μ i else 0) :
    ∃ f : I → J → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≠ 0 → S i j) ∧
      (∀ i, ∑ j, ν j * f i j = 1) ∧ (∀ j, ∑ i, μ i * f i j = 1) ∧
      ∑ i, ∑ j, μ i * ν j * f i j ^ 2 ≤ 2 ∧
      ∑ i, ∑ j, μ i * ν j * f i j * Real.log (f i j) ≤ Real.log 2 := by
  obtain ⟨f, h0, hS, hrow, hcol, -, h2, -⟩ :=
    exists_density μ ν hμ hν hμ1 hν1 S rows columns
  exact ⟨f, h0, hS, hrow, hcol, h2,
    (sum_mul_log_le hμ hν hμ1 h0 hrow h2).trans (by linarith)⟩

end DenseLinks
