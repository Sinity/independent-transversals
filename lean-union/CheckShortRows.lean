module

public import ShortRows

/-!
# What is proved, from Mathlib definitions only

`R` is the finite set of rows, `L r` the finite set of labels of row `r`, and `G` a graph on all
labels. An independent transversal is a choice `x` of one label from each row with no edge between
two chosen labels. Edges inside a row play no role. The conflicts of a label are its neighbours in
the other rows. The number of rows is `n = Fintype.card R`.

In the first two theorems every label has at most `d` conflicts.

* `short_rows`: if the rows have at most `2 * d` labels each, and at least `2 * d * (n - 1) + k`
  in all, then there are at least `k * d ^ (n - 1) / 14000 ^ n` independent transversals.
  Write the sizes as `(2 - aᵣ) d`. If `ε = 2 - ∑ aᵣ > 0`, then `k = ε d` is allowed, and the bound
  is `ε (d / 14000) ^ n`.
* `through_every_label`: if every row has `2 * d` labels, then every label lies in at least
  `(d / 14000) ^ (n - 1)` independent transversals.

In the other theorems every row has `r` labels, and the union condition holds: if two labels are in
conflict, then at most `r` labels are in conflict with one of them or with both.

* `union_condition`: let `0 < c ≤ 1` and `L = log (1 / c)`, and let `h` be the number of rows that
  contain a label with more than `(1 - c) r` conflicts. Then there are at least
  `(c r / (50 (7 + 2 L))) ^ (n - h) * (c r / (3000 n (1 + log n + L))) ^ h` independent
  transversals.
* `union_condition_no_cap`: there are at least `0.98 (r / (12 n (1 + log n))) ^ n` independent
  transversals.
* `union_condition_partial`: let `0 < ε ≤ 1` and `k = 12 / ε * (1 + log (1 / ε)) ≤ r`. Then there
  are at least `0.98 (r / k) ^ ((1 - ε) n)` sets of labels without conflicts that have at most one
  label in every row and miss at most `ε n` rows.
-/

public section

theorem short_rows {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*} [∀ r, Finite (L r)]
    (d k : ℕ) (size : ∀ r, Nat.card (L r) ≤ 2 * d)
    (total : 2 * d * (Fintype.card R - 1) + k ≤ ∑ r, Nat.card (L r))
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    k * d ^ (Fintype.card R - 1) ≤ 14000 ^ Fintype.card R *
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  ShortRows.mul_pow_le_count d k size total G degree

theorem through_every_label {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Finite (L r)]
    (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) (v : Σ r, L r) :
    d ^ (Fintype.card R - 1) ≤ 14000 ^ (Fintype.card R - 1) *
      {x : ∀ r, L r | x v.1 = v.2 ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  ShortRows.pow_le_count_through d size G degree v

theorem union_condition {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)]
    {r : ℕ} (size : ∀ s, Nat.card (L s) = r) (G : SimpleGraph (Σ s, L s))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {h : ℕ}
    (heavy : {s | ∃ a : L s, (1 - c) * r < {u | u.1 ≠ s ∧ G.Adj ⟨s, a⟩ u}.ncard}.ncard = h) :
    (c * r / (50 * (7 + 2 * Real.log (1 / c)))) ^ (Fintype.card R - h) *
      (c * r / (3000 * Fintype.card R *
        (1 + Real.log (Fintype.card R) + Real.log (1 / c)))) ^ h ≤
      {x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard :=
  ShortRows.le_count_of_union size G union hc hc1 heavy

theorem union_condition_no_cap {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)]
    {r : ℕ} (size : ∀ s, Nat.card (L s) = r) (G : SimpleGraph (Σ s, L s))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r) :
    0.98 * (r / (12 * Fintype.card R * (1 + Real.log (Fintype.card R)))) ^ Fintype.card R ≤
      ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) :=
  ShortRows.le_count_of_union_start size G union

theorem union_condition_partial {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)]
    {r : ℕ} (size : ∀ s, Nat.card (L s) = r) (G : SimpleGraph (Σ s, L s))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hk : 12 / ε * (1 + Real.log (1 / ε)) ≤ r) :
    0.98 * (r / (12 / ε * (1 + Real.log (1 / ε)))) ^ ((1 - ε) * Fintype.card R) ≤
      ({T : Finset (Σ s, L s) | (∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 → u = v) ∧
        (∀ u ∈ T, ∀ v ∈ T, u.1 ≠ v.1 → ¬ G.Adj u v) ∧
        Fintype.card R - ε * Fintype.card R ≤ T.card}.ncard : ℝ) :=
  ShortRows.le_count_partial size G union h0 h1 hk

#print axioms short_rows
#print axioms through_every_label
#print axioms union_condition
#print axioms union_condition_no_cap
#print axioms union_condition_partial
