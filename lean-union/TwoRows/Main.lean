module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import TwoRows.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two rows as labels of a graph

The bound `1 / 2` with its case of equality, for weights and for counts.
-/

public section

namespace TwoRows

open Finset

variable {L : Fin 2 → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} {G : SimpleGraph (Σ i, L i)}

open scoped Classical in
/-- The matrix of the conflicts. -/
private noncomputable def matrix (G : SimpleGraph (Σ i, L i)) (a : L 0) (b : L 1) : ℝ :=
  if G.Adj ⟨0, a⟩ ⟨1, b⟩ then 1 else 0

omit [∀ i, Fintype (L i)] in
private theorem matrix_nonneg (a : L 0) (b : L 1) : 0 ≤ matrix G a b := by
  unfold matrix
  split_ifs <;> simp

open scoped Classical in
private theorem sum_adj_zero (a : L 0) :
    ∑ b with G.Adj ⟨0, a⟩ ⟨1, b⟩, w ⟨1, b⟩ = ∑ b, matrix G a b * w ⟨1, b⟩ := by
  simp only [matrix, ite_mul, one_mul, zero_mul, sum_filter]

open scoped Classical in
private theorem sum_adj_one (b : L 1) :
    ∑ a with G.Adj ⟨1, b⟩ ⟨0, a⟩, w ⟨0, a⟩ = ∑ a, matrix G a b * w ⟨0, a⟩ := by
  simp only [matrix, ite_mul, one_mul, zero_mul, sum_filter, G.adj_comm ⟨1, b⟩]

open scoped Classical in
private theorem sum_eq_sum_matrix :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ =
      ∑ a, ∑ b, (1 - matrix G a b) * (w ⟨0, a⟩ * w ⟨1, b⟩) := by
  rw [sum_filter, ← (piFinTwoEquiv L).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have h : (∀ i j, i ≠ j → ¬ G.Adj ⟨i, (piFinTwoEquiv L).symm (a, b) i⟩
      ⟨j, (piFinTwoEquiv L).symm (a, b) j⟩) ↔ ¬ G.Adj ⟨0, a⟩ ⟨1, b⟩ := by
    refine ⟨fun h ↦ h 0 1 zero_ne_one, fun h i j hij ↦ ?_⟩
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, 1 => exact h
    | 1, 0 => exact fun h' ↦ h h'.symm
    | 1, 1 => exact (hij rfl).elim
  rw [if_congr h rfl rfl, Fin.prod_univ_two, matrix]
  by_cases h' : G.Adj ⟨0, a⟩ ⟨1, b⟩
  · simp [h']
  · simp only [h', not_false_eq_true, ite_true, ite_false, sub_zero, one_mul]
    rfl

open scoped Classical in
private theorem half_add_le_sum (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    1 / 2 + ∑ a, w ⟨0, a⟩ * (∑ b, matrix G a b * w ⟨1, b⟩ - 1 / 2) ^ 2 +
        ∑ b, w ⟨1, b⟩ * (∑ a, matrix G a b * w ⟨0, a⟩ - 1 / 2) ^ 2 ≤
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  rw [sum_eq_sum_matrix]
  refine half_add_le (fun a ↦ nonneg ⟨0, a⟩) (fun b ↦ nonneg ⟨1, b⟩) (total 0) (total 1)
    matrix_nonneg fun a b hab ↦ ?_
  have h : G.Adj ⟨0, a⟩ ⟨1, b⟩ := by
    by_contra h
    exact hab (by simp [matrix, h])
  have h' := union ⟨0, a⟩ ⟨1, b⟩ zero_ne_one h
  rw [sum_filter, Fintype.sum_sigma, Fin.sum_univ_two] at h'
  rw [← sum_adj_zero, ← sum_adj_one, sum_filter, sum_filter, add_comm]
  simpa using h'

open scoped Classical in
/-- **Two rows with weights.** -/
theorem half_le (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    1 / 2 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  refine le_trans ?_ (half_add_le_sum nonneg total union)
  rw [add_assoc]
  exact le_add_of_nonneg_right (add_nonneg
    (sum_nonneg fun a _ ↦ mul_nonneg (nonneg _) (sq_nonneg _))
    (sum_nonneg fun b _ ↦ mul_nonneg (nonneg _) (sq_nonneg _)))

open scoped Classical in
/-- **The case of equality** for two rows with weights. -/
theorem eq_half_iff (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 1 / 2 ↔
    ∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 2 := by
  constructor
  · intro eq
    have h := half_add_le_sum nonneg total union
    have h0 : ∀ a ∈ univ, 0 ≤ w ⟨0, a⟩ * (∑ b, matrix G a b * w ⟨1, b⟩ - 1 / 2) ^ 2 :=
      fun a _ ↦ mul_nonneg (nonneg _) (sq_nonneg _)
    have h1 : ∀ b ∈ univ, 0 ≤ w ⟨1, b⟩ * (∑ a, matrix G a b * w ⟨0, a⟩ - 1 / 2) ^ 2 :=
      fun b _ ↦ mul_nonneg (nonneg _) (sq_nonneg _)
    have h0' := sum_nonneg h0
    have h1' := sum_nonneg h1
    have hsq : ∀ {m s : ℝ}, m * (s - 1 / 2) ^ 2 = 0 → 0 < m → s = 1 / 2 := fun h hm ↦
      sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h).resolve_left hm.ne'))
    intro i j hij a ha
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 1, 1 => exact (hij rfl).elim
    | 0, 1 =>
      rw [sum_adj_zero]
      exact hsq ((sum_eq_zero_iff_of_nonneg h0).mp (by linarith) a (mem_univ a)) ha
    | 1, 0 =>
      rw [sum_adj_one]
      exact hsq ((sum_eq_zero_iff_of_nonneg h1).mp (by linarith) a (mem_univ a)) ha
  · intro h
    have h' : ∀ a, w ⟨0, a⟩ * ∑ b, matrix G a b * w ⟨1, b⟩ = w ⟨0, a⟩ * (1 / 2) := fun a ↦ by
      rcases (nonneg ⟨0, a⟩).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · rw [← sum_adj_zero, h 0 1 zero_ne_one a h0]
    rw [sum_eq_sum_matrix, sum_no_conflict (a := fun a ↦ w ⟨0, a⟩) (b := fun b ↦ w ⟨1, b⟩)
      (total 0) (total 1), sum_congr rfl fun a _ ↦ h' a, ← sum_mul, total 0]
    norm_num

omit [∀ i, Fintype (L i)] in
/-- **Two rows with `r` labels each**, with the case of equality. -/
theorem sq_le_count [∀ i, Finite (L i)] {r : ℕ} (hr : 0 < r) (size : ∀ i, Nat.card (L i) = r)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    r ^ 2 ≤ 2 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard ∧
    (2 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = r ^ 2 ↔
      ∀ i j, i ≠ j → ∀ a, 2 * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) := by
  classical
  have (i : Fin 2) : Fintype (L i) := Fintype.ofFinite _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'' : (0 : ℝ) < 1 / r := by positivity
  have nonneg : ∀ _ : Σ i, L i, (0 : ℝ) ≤ 1 / r := fun _ ↦ hr''.le
  have total : ∀ i, ∑ _l : L i, (1 / r : ℝ) = 1 := fun i ↦ by
    rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul]
    field_simp
  have union' : ∀ u v : Σ i, L i, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), (1 / r : ℝ) ≤ 1 := by
    intro u v huv h
    have := union u v huv h
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hr']
    exact_mod_cast this
  have count : ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩,
      ∏ _i : Fin 2, (1 / r : ℝ) =
        {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard / r ^ 2 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
    rw [one_div_pow, mul_one_div]
  have mass : ∀ i j (a : L i), ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, (1 / r : ℝ) = 1 / 2 ↔
      2 * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r := by
    intro i j a
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, sum_const, nsmul_eq_mul, mul_one_div,
      div_eq_div_iff hr'.ne' two_ne_zero, one_mul, mul_comm]
    norm_cast
  have h1 := half_le (w := fun _ ↦ (1 / r : ℝ)) nonneg total union'
  have h2 := eq_half_iff (w := fun _ ↦ (1 / r : ℝ)) nonneg total union'
  simp only [count, mass, hr'', forall_const] at h1 h2
  constructor
  · rw [div_le_div_iff₀ two_pos (by positivity), one_mul, mul_comm] at h1
    exact_mod_cast h1
  · rw [← h2, div_eq_div_iff (by positivity) two_ne_zero, one_mul, mul_comm]
    norm_cast

end TwoRows
