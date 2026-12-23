module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Two inequalities for the weights of the local steps -/

namespace ConstantTen

open Finset

/-- The weights of the steps with one or two helpers, seen from the new transversal. -/
theorem weights_le {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) (h0 : ∀ j, 0 ≤ t j)
    (h1 : ∑ j, t j ≤ 1) :
    ∑ j, t j / (2 - t j) + ∑ j, ∑ k ∈ univ.erase j, t j * t k / (2 - t j - t k) ≤ 19 / 16 := by
  have hle (j) : t j ≤ 1 := (single_le_sum (fun i _ ↦ h0 i) (mem_univ j)).trans h1
  have key (a : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) : 1 / (2 - a) ≤ (1 + a) / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have pair (j k) (hjk : k ∈ univ.erase j) :
      t j * t k / (2 - t j - t k) ≤ t j * t k * ((1 + t j + t k) / 2) := by
    have : t j + t k ≤ 1 := by
      rw [← sum_pair (ne_of_mem_erase hjk).symm]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ h0 i).trans h1
    have := key (t j + t k) (add_nonneg (h0 j) (h0 k)) this
    rw [div_eq_mul_one_div, sub_sub, add_assoc]
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (h0 j) (h0 k))
  have point (a : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) :
      a / (2 - a) + a ^ 2 / 2 - a ^ 3 ≤ 11 / 16 * a := by
    have : 1 / (2 - a) ≤ 11 / 16 - a / 2 + a ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - a) (sq_nonneg (a - 1 / 2)),
        sq_nonneg (a - 7 / 16)]
    have := mul_le_mul_of_nonneg_left this ‹0 ≤ a›
    rw [div_eq_mul_one_div]
    linarith
  set S := ∑ j, t j
  have hS : 0 ≤ S := sum_nonneg fun j _ ↦ h0 j
  have full (j) : ∑ k ∈ univ.erase j, t j * t k * ((1 + t j + t k) / 2) =
      (t j + t j ^ 2) / 2 * S + t j / 2 * (∑ k, t k ^ 2) - (t j ^ 2 / 2 + t j ^ 3) := by
    rw [sum_erase_eq_sub (mem_univ j), mul_sum, mul_sum, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun k _ ↦ by ring
    · ring
  calc
    _ ≤ ∑ j, t j / (2 - t j) + ∑ j, ((t j + t j ^ 2) / 2 * S + t j / 2 * (∑ k, t k ^ 2) -
        (t j ^ 2 / 2 + t j ^ 3)) := by
      gcongr with j
      exact (sum_le_sum fun k hk ↦ pair j k hk).trans_eq (full j)
    _ = ∑ j, (t j / (2 - t j) - t j ^ 2 / 2 - t j ^ 3) + S ^ 2 / 2 + S * ∑ k, t k ^ 2 := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div]
      ring
    _ ≤ ∑ j, (t j / (2 - t j) - t j ^ 2 / 2 - t j ^ 3) + 1 / 2 + ∑ k, t k ^ 2 := by
      have : 0 ≤ ∑ k, t k ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
      gcongr
      · nlinarith
      · nlinarith
    _ = ∑ j, (t j / (2 - t j) + t j ^ 2 / 2 - t j ^ 3) + 1 / 2 := by
      rw [add_right_comm, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ j, 11 / 16 * t j + 1 / 2 := by
      gcongr with j
      exact point _ (h0 j) (hle j)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith

/-- The number `p` of pairs of new labels for two helpers. -/
theorem pairs_ge {d s b x y p : ℝ} (hd : 0 < d) (hs : s ≤ d) (hb : 0 ≤ b)
    (hx : x ≤ 2 * d) (hy : y ≤ 2 * d) (hxy : 4 * d - s - b ≤ x + y) (hp : 0 ≤ p)
    (h1 : x * (y - d) ≤ p) (h2 : y * (x - d) ≤ p) :
    1 - b / d ≤ 2 * p / (d * (2 * d - s)) := by
  wlog h : x ≤ y generalizing x y
  · exact this hy hx (by linarith) h2 h1 (by linarith)
  have h2d : 0 < 2 * d - s := by linarith
  rcases le_total d b with hbd | hbd
  · have : 1 ≤ b / d := by rwa [one_le_div hd]
    have : 0 ≤ 2 * p / (d * (2 * d - s)) := by positivity
    linarith
  rw [one_sub_div hd.ne', div_le_div_iff₀ hd (by positivity)]
  suffices (2 * d - s) * (d - b) / 2 ≤ p by nlinarith
  refine le_trans ?_ h1
  have hy' : d ≤ y := by linarith
  have h3 : (4 * d - s - b - y) * (y - d) ≤ x * (y - d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine le_trans ?_ h3
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * y - (4 * d - s - b)) (by linarith : 0 ≤ 2 * d - y),
    mul_nonneg (by linarith : 0 ≤ 2 * d - s - b) (by linarith : 0 ≤ y - d),
    mul_nonneg hb (by linarith : 0 ≤ d - s)]

end ConstantTen
