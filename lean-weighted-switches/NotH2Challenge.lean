module

public import Mathlib

/-! The statements of `NotH2.lean` without proofs, for Comparator. -/

@[expose] public section

namespace OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- The degree of `v`, counted by filtering the finite vertex set. -/
noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

end OMA.S_independent_transversals_count_at_twice_maximum_degree

namespace OMA.NotH2

open Finset

/-- Hypothesis `H2` of the reduction, copied word for word. -/
def H2 : Prop :=
  open Classical in
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d) →
      (∀ i x y, ¬ G.Adj (i, x) (i, y)) →
      ∀ t : ℝ, 0 < t → t < 1 →
        let K (f : Fin n → Fin (2 * d)) : ℕ :=
          (Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2))).card
        let row (f : Fin n → Fin (2 * d)) (i : Fin n) (y : Fin (2 * d)) : ℕ :=
          (Finset.univ.filter (fun j : Fin n => i ≠ j ∧ G.Adj (i, y) (j, f j))).card
        (d : ℝ) * (∑ f : Fin n → Fin (2 * d), (K f : ℝ) * ((K f : ℝ) - 1) * t ^ K f) ≤
          ((n : ℝ) - 1) * (∑ f : Fin n → Fin (2 * d),
            (∑ i : Fin n, ∑ y : Fin (2 * d),
              (↑(row f i (f i) - row f i y : ℕ) : ℝ) ^ 2) * t ^ K f)

/-- The weaker inequality (`SignCondition`) through which the reduction uses `H2`. -/
def SecondCondition : Prop :=
  open Classical in
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d) →
      (∀ i x y, ¬ G.Adj (i, x) (i, y)) →
      ∀ t : ℝ, 0 < t → t < 1 →
        let K (f : Fin n → Fin (2 * d)) : ℕ :=
          (Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2))).card
        ∑ f : Fin n → Fin (2 * d),
          ((K f : ℝ) * ((K f : ℝ) - 1) - t ^ 2 * ((n : ℝ) - K f) * ((n : ℝ) - K f - 1)) *
            t ^ K f ≤ 0

theorem not_H2 : ¬ H2 := by
  sorry

theorem not_secondCondition : ¬ SecondCondition := by
  sorry

end OMA.NotH2
