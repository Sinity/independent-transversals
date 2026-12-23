module

public import FourRows.Certificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Four rows

* `three_div_le`: the bound `3 / 32` for the probability that one label from each of four weighted
  rows, chosen independently, are free of conflicts.
* `three_mul_pow_le_count`: at least `3 * r ^ 4 / 32` independent transversals, if every row has
  `r` labels and the neighbourhoods of two labels in conflict cover at most `r` labels.
* `eq_three_div_iff`, `count_eq_iff`: the bound is attained exactly for four equal classes.
* `add_terms_le`: the inequality with two more terms, for every graph.
-/

public section

open Finset Rows

namespace FourRows

variable {L : Fin 4 → Type*}

section

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v)
  (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) {H : SimpleGraph (Σ i, L i)}
include nonneg total

open scoped Classical in
/-- **Four rows with weights.** -/
theorem three_div_le (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    3 / 32 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  exact_mod_cast div_le_of_mean nonneg total union le_mean

open scoped Classical in
/-- **The bound is attained exactly for four equal classes.** -/
theorem eq_three_div_iff (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 3 / 32 ↔
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 4) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  refine ⟨fun eq ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast classes_of_eq (a := 3) (b := 32) nonneg total union mass_eq
      (by exact_mod_cast eq)
  · rw [sum_eq_prod_of_classes nonneg total h.1 h.2]
    norm_num [prod_range_succ]

open scoped Classical in
/-- **Four rows, for every graph.** -/
theorem add_terms_le :
    3 / 32 + 13 / 2 * unionTerm w H + 64 / 66825 * spread w H ≤
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  have h := Rows.add_terms_le (m := 2) nonneg total H (by decide +kernel) add_deviation_le
  have h1 : (slack / scale : ℝ) = 13 / 2 := by norm_num [slack, scale]
  have h2 : ((262144 * 4 ^ 4 : ℕ) / scale : ℝ) = 64 / 66825 := by norm_num [scale]
  rw [h1, h2] at h
  exact_mod_cast h

end

/-- **Four rows with `r` labels each.** -/
theorem three_mul_pow_le_count [∀ i, Finite (L i)] (r : ℕ) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    3 * r ^ 4 ≤ 32 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard :=
  mul_pow_le_count (by norm_num) r size H union le_mean

/-- **The case of equality for counts.** -/
theorem count_eq_iff [∀ i, Finite (L i)] {r : ℕ} (hr : 0 < r) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    32 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 3 * r ^ 4 ↔
    (∀ i j, i ≠ j → ∀ a, 4 * {b | H.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
    ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  classical
  refine Rows.count_eq_iff (by norm_num) hr H ?_
  intro _
  exact_mod_cast eq_three_div_iff (w := fun _ ↦ (1 / r : ℝ)) (fun _ ↦ by positivity)
    (uniform_total hr size) (uniform_union hr union)

end FourRows
