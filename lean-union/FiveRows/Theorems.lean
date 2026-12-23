module

public import FiveRows.Certificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Five rows

* `twentyFour_div_le`: the bound `24 / 625` for the probability that one label from each of five
  weighted rows, chosen independently, are free of conflicts.
* `twentyFour_mul_pow_le_count`: at least `24 * r ^ 5 / 625` independent transversals, if every row
  has `r` labels and the neighbourhoods of two labels in conflict cover at most `r` labels.
* `eq_twentyFour_div_iff`, `count_eq_iff`: the bound is attained exactly for five equal classes.
* `add_terms_le`: the inequality with two more terms, for every graph.
-/

public section

open Finset Rows

namespace FiveRows

variable {L : Fin 5 → Type*}

section

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v)
  (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) {H : SimpleGraph (Σ i, L i)}
include nonneg total

open scoped Classical in
/-- **Five rows with weights.** -/
theorem twentyFour_div_le (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    24 / 625 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  exact_mod_cast div_le_of_mean nonneg total union le_mean

open scoped Classical in
/-- **The bound is attained exactly for five equal classes.** -/
theorem eq_twentyFour_div_iff (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 24 / 625 ↔
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 5) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  refine ⟨fun eq ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast classes_of_eq (a := 24) (b := 625) nonneg total union mass_eq
      (by exact_mod_cast eq)
  · rw [sum_eq_prod_of_classes nonneg total h.1 h.2]
    norm_num [prod_range_succ]

open scoped Classical in
/-- **Five rows, for every graph.** -/
theorem add_terms_le :
    24 / 625 + 154 / 25 * unionTerm w H + 65536 / 256111875 * spread w H ≤
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  have h := Rows.add_terms_le (m := 3) nonneg total H (by decide +kernel) add_deviation_le
  have h1 : (slack / scale : ℝ) = 154 / 25 := by norm_num [slack, scale]
  have h2 : ((8796093022208 * 5 ^ 4 * 2 : ℕ) / scale : ℝ) = 65536 / 256111875 := by norm_num [scale]
  rw [h1, h2] at h
  exact_mod_cast h

end

/-- **Five rows with `r` labels each.** -/
theorem twentyFour_mul_pow_le_count [∀ i, Finite (L i)] (r : ℕ) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    24 * r ^ 5 ≤ 625 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard :=
  mul_pow_le_count (by norm_num) r size H union le_mean

/-- **The case of equality for counts.** -/
theorem count_eq_iff [∀ i, Finite (L i)] {r : ℕ} (hr : 0 < r) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    625 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 24 * r ^ 5 ↔
    (∀ i j, i ≠ j → ∀ a, 5 * {b | H.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
    ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  classical
  refine Rows.count_eq_iff (by norm_num) hr H ?_
  intro _
  exact_mod_cast eq_twentyFour_div_iff (w := fun _ ↦ (1 / r : ℝ)) (fun _ ↦ by positivity)
    (uniform_total hr size) (uniform_union hr union)

end FiveRows
