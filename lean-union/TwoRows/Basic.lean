module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two rows as a matrix

The rows are `α` and `β` with weights `a` and `b` of sum `1`, and `c x y` is `1` if `x` and `y` are
in conflict and `0` otherwise. Let `f x` and `g y` be the weights of the labels in conflict with `x`
and with `y`, and `e` the probability of a conflict. The union condition is `f x + g y ≤ 1` for all
conflicts. Its average over the conflicts is `∑ a f ^ 2 + ∑ b g ^ 2 ≤ e`, and `∑ a f = ∑ b g = e`,
so `∑ a (f - 1 / 2) ^ 2 + ∑ b (g - 1 / 2) ^ 2 ≤ 1 / 2 - e`.
-/

public section

namespace TwoRows

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] {a : α → ℝ} {b : β → ℝ} {c : α → β → ℝ}

/-- The probability of no conflict. -/
theorem sum_no_conflict (ha : ∑ x, a x = 1) (hb : ∑ y, b y = 1) :
    ∑ x, ∑ y, (1 - c x y) * (a x * b y) = 1 - ∑ x, a x * ∑ y, c x y * b y := by
  have h : ∑ x, ∑ y, a x * b y = 1 := by rw [← sum_mul_sum, ha, hb, one_mul]
  simp only [sub_mul, one_mul, sum_sub_distrib, h, mul_sum]
  exact congrArg _ (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring)

private theorem sum_mul_sub_sq (f : α → ℝ) (ha : ∑ x, a x = 1) :
    ∑ x, a x * (f x - 1 / 2) ^ 2 = ∑ x, a x * f x ^ 2 - ∑ x, a x * f x + 1 / 4 := by
  have h : ∀ x, a x * (f x - 1 / 2) ^ 2 = a x * f x ^ 2 - a x * f x + a x * (1 / 4) :=
    fun x ↦ by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, ha, one_mul]

/-- **Two rows**, with the distance from the case of equality. -/
theorem half_add_le (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ y, 0 ≤ b y) (ha : ∑ x, a x = 1)
    (hb : ∑ y, b y = 1) (hc : ∀ x y, 0 ≤ c x y)
    (union : ∀ x y, c x y ≠ 0 → ∑ y, c x y * b y + ∑ x, c x y * a x ≤ 1) :
    1 / 2 + ∑ x, a x * (∑ y, c x y * b y - 1 / 2) ^ 2 + ∑ y, b y * (∑ x, c x y * a x - 1 / 2) ^ 2 ≤
      ∑ x, ∑ y, (1 - c x y) * (a x * b y) := by
  rw [sum_no_conflict ha hb]
  obtain ⟨f, hf⟩ : ∃ f : α → ℝ, ∀ x, f x = ∑ y, c x y * b y := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : β → ℝ, ∀ y, g y = ∑ x, c x y * a x := ⟨_, fun _ ↦ rfl⟩
  simp only [← hf, ← hg] at union ⊢
  have hmean : ∑ x, a x * f x = ∑ y, b y * g y := by
    simp only [hf, hg, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by ring
  have hle : ∑ x, ∑ y, a x * b y * c x y * (f x + g y) ≤ ∑ x, ∑ y, a x * b y * c x y := by
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
    by_cases h : c x y = 0
    · simp [h]
    · exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ha0 x) (hb0 y)) (hc x y)) (union x y h)
  have hright : ∑ x, ∑ y, a x * b y * c x y = ∑ x, a x * f x := by
    simp only [hf, mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  have hleft : ∑ x, ∑ y, a x * b y * c x y * (f x + g y) =
      ∑ x, a x * f x ^ 2 + ∑ y, b y * g y ^ 2 := by
    have h1 : ∑ x, a x * f x ^ 2 = ∑ x, ∑ y, a x * b y * c x y * f x := by
      refine sum_congr rfl fun x _ ↦ ?_
      have h : ∑ y, a x * b y * c x y = a x * f x := by
        rw [hf, mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
      rw [← sum_mul, h, sq, mul_assoc]
    have h2 : ∑ y, b y * g y ^ 2 = ∑ x, ∑ y, a x * b y * c x y * g y := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      have h : ∑ x, a x * b y * c x y = b y * g y := by
        rw [hg, mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
      rw [← sum_mul, h, sq, mul_assoc]
    simp only [h1, h2, ← sum_add_distrib, mul_add]
  have h1 := sum_mul_sub_sq f ha
  have h2 := sum_mul_sub_sq g hb
  linarith

end TwoRows
