module

public import FewHeavy

/-!
# The verified statements on few heavy labels, from Mathlib definitions only

`R` is the finite set of rows and `n = Fintype.card R`. Every row `s` has a set `L s` of `r` labels,
and `G` is a graph on all labels. The conflicts of a label are its neighbours in the other rows;
edges inside a row play no role. An independent transversal is a choice `x` of one label from each
row with no edge between two chosen labels. The union condition holds: if two labels are in
conflict, then at most `r` labels are in conflict with one of them or with both.

A label is heavy if it has more than `(1 - c) r` conflicts, where `0 < c ≤ 1`. The heavy labels can
be in any rows.

* `few_heavy`: if at most `h r` labels are heavy, then with `L = log (1 / c)` there are at least
  `(c r / (50 (7 + 2 L))) ^ n * (10 ^ 5 n ^ 2 (1 + log n)) ^ (-(5 h / (2 c) + 2))` independent
  transversals.
* `few_heavy_exponential`: for fixed `c` and `η` there is a `c' > 0` such that there are at least
  `(c' r) ^ n` independent transversals if at most `η n r / (1 + log n)` labels are heavy.
-/

public section

theorem few_heavy {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)]
    {r : ℕ} (size : ∀ s, Nat.card (L s) = r) (G : SimpleGraph (Σ s, L s))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {h : ℝ}
    (heavy : ({v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard}.ncard : ℝ) ≤ h * r) :
    (c * r / (50 * (7 + 2 * Real.log (1 / c)))) ^ Fintype.card R *
      (10 ^ 5 * Fintype.card R ^ 2 * (1 + Real.log (Fintype.card R))) ^ (-(5 * h / (2 * c) + 2)) ≤
      ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) :=
  ShortRows.le_count_of_few_heavy size G union hc hc1 heavy

theorem few_heavy_exponential {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {R : Type*} [Fintype R] {L : R → Type*} [∀ s, Finite (L s)] {r : ℕ},
      (∀ s, Nat.card (L s) = r) → ∀ G : SimpleGraph (Σ s, L s),
      (∀ u v, u.1 ≠ v.1 → G.Adj u v →
        {w | (w.1 ≠ u.1 ∧ G.Adj u w) ∨ (w.1 ≠ v.1 ∧ G.Adj v w)}.ncard ≤ r) →
      ({v | (1 - c) * r < {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard}.ncard : ℝ) ≤
        η * Fintype.card R * r / (1 + Real.log (Fintype.card R)) →
      (c' * r) ^ Fintype.card R ≤
        ({x : ∀ s, L s | ∀ s t, s ≠ t → ¬ G.Adj ⟨s, x s⟩ ⟨t, x t⟩}.ncard : ℝ) :=
  ShortRows.exists_pow_le_count_of_few_heavy hc hc1 hη

#print axioms few_heavy
#print axioms few_heavy_exponential
