module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Means over the choices of one label from each row

A row `i` is a probability distribution `w i` on the labels. A choice `x` takes one label from each
row, with probability `prob w x`.

* `mean_update`: the label of one row may be drawn again.
* `mean_mul`: functions of different rows are independent.
-/

@[expose] public section

namespace ClearRows

open Finset Function

variable {I V : Type*} [Fintype I]

/-- The probability of a choice. -/
def prob (w : I → V → ℝ) (x : I → V) : ℝ := ∏ i, w i (x i)

lemma prob_nonneg {w : I → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u) (x : I → V) : 0 ≤ prob w x :=
  prod_nonneg fun i _ ↦ w0 i (x i)

variable [DecidableEq I] [Fintype V] {w : I → V → ℝ}

lemma sum_prob (w1 : ∀ i, ∑ u, w i u = 1) : ∑ x, prob w x = 1 := by
  simp only [prob]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [w1]

/-- The mean of a function of the choice. -/
def mean (w : I → V → ℝ) (f : (I → V) → ℝ) : ℝ := ∑ x, prob w x * f x

lemma mean_const (w1 : ∀ i, ∑ u, w i u = 1) (a : ℝ) : mean w (fun _ ↦ a) = a := by
  rw [mean, ← sum_mul, sum_prob w1, one_mul]

lemma mean_add (f g : (I → V) → ℝ) : mean w (fun x ↦ f x + g x) = mean w f + mean w g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_sub (f g : (I → V) → ℝ) : mean w (fun x ↦ f x - g x) = mean w f - mean w g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma mean_mul_left (a : ℝ) (f : (I → V) → ℝ) : mean w (fun x ↦ a * f x) = a * mean w f := by
  simp only [mean, mul_sum, mul_left_comm]

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → (I → V) → ℝ) :
    mean w (fun x ↦ ∑ k ∈ s, f k x) = ∑ k ∈ s, mean w (f k) := by
  simp only [mean, mul_sum]
  exact sum_comm

/-- Choices without weight do not count. -/
lemma mean_mono (w0 : ∀ i u, 0 ≤ w i u) {f g : (I → V) → ℝ}
    (h : ∀ x, (∀ i, w i (x i) ≠ 0) → f x ≤ g x) : mean w f ≤ mean w g := by
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hx : prob w x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (h x fun i ↦ prod_ne_zero_iff.mp hx i (mem_univ i))
      (prob_nonneg w0 x)

/-- Choices without weight do not count. -/
lemma mean_congr {f g : (I → V) → ℝ} (h : ∀ x, (∀ i, w i (x i) ≠ 0) → f x = g x) :
    mean w f = mean w g := by
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : prob w x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [h x fun i ↦ prod_ne_zero_iff.mp hx i (mem_univ i)]

/-- The names of the rows do not matter. -/
lemma mean_comp {J : Type*} [Fintype J] [DecidableEq J] (e : J ≃ I) (f : (J → V) → ℝ) :
    mean (w ∘ e) f = mean w fun x ↦ f (x ∘ e) := by
  rw [mean, mean, ← (e.arrowCongr (Equiv.refl V)).sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  have h : e.arrowCongr (Equiv.refl V) x ∘ e = x := by ext; simp
  rw [h, prob, prob, ← e.prod_comp]
  simp

/-- The label of row `i` may be drawn again. -/
lemma mean_update (w1 : ∀ i, ∑ u, w i u = 1) (i : I) (f : (I → V) → ℝ) :
    mean w f = mean w fun x ↦ ∑ u, w i u * f (update x i u) := by
  have swap (x : I → V) (u : V) : prob w (update x i u) * w i (x i) = prob w x * w i u := by
    have h : ∏ j ∈ univ.erase i, w j (update x i u j) = ∏ j ∈ univ.erase i, w j (x j) :=
      prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [prob, prob, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), h,
      update_self]
    ring
  have h1 : mean w f = ∑ p : (I → V) × V, prob w p.1 * w i p.2 * f p.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, w1, mul_one]
  have h2 : (mean w fun x ↦ ∑ u, w i u * f (update x i u)) =
      ∑ p : (I → V) × V, prob w p.1 * w i p.2 * f (update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring
  have inv : Involutive fun p : (I → V) × V ↦ (update p.1 i p.2, p.1 i) := fun p ↦ by simp
  rw [h1, h2, ← Equiv.sum_comp (inv.toPerm _)]
  exact sum_congr rfl fun p _ ↦ by simp [swap]

/-- The mean of a function of one label. -/
lemma mean_one (w1 : ∀ i, ∑ u, w i u = 1) (i : I) (f : V → ℝ) :
    mean w (fun x ↦ f (x i)) = ∑ u, w i u * f u := by
  rw [mean_update w1 i]
  simp only [update_self]
  exact mean_const w1 _

/-- The mean of a function of two labels. -/
lemma mean_pair (w1 : ∀ i, ∑ u, w i u = 1) {i j : I} (h : i ≠ j) (f : V → V → ℝ) :
    mean w (fun x ↦ f (x i) (x j)) = ∑ u, ∑ v, w i u * w j v * f u v := by
  rw [mean_update w1 i, mean_update w1 j]
  simp only [update_self, update_of_ne h.symm]
  rw [mean, ← sum_mul, sum_prob w1, one_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring

/-- **Functions of different rows are independent.** -/
lemma mean_mul (w1 : ∀ i, ∑ u, w i u = 1) (S : Finset I) {f g : (I → V) → ℝ}
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) :
    mean w (fun x ↦ f x * g x) = mean w f * mean w g := by
  let σ (p : (I → V) × (I → V)) : (I → V) × (I → V) := (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
  have inv : Involutive σ := fun p ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> by_cases h : i ∈ S <;> simp [σ, h]
  have hσ (p : (I → V) × (I → V)) :
      prob w (σ p).1 * prob w (σ p).2 = prob w p.1 * prob w p.2 := by
    simp only [prob, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases h : i ∈ S <;> simp [σ, h, mul_comm]
  have h1 : mean w (fun x ↦ f x * g x) =
      ∑ p : (I → V) × (I → V), prob w p.1 * prob w p.2 * (f p.1 * g p.1) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, sum_prob w1, mul_one]
  have h2 : mean w f * mean w g =
      ∑ p : (I → V) × (I → V), prob w p.1 * prob w p.2 * (f p.1 * g p.2) := by
    rw [Fintype.sum_prod_type, mean, mean, sum_mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  rw [h1, h2, ← Equiv.sum_comp (inv.toPerm _)]
  refine sum_congr rfl fun p _ ↦ ?_
  change prob w (σ p).1 * prob w (σ p).2 * (f (σ p).1 * g (σ p).1) = _
  rw [hσ, hf (σ p).1 p.1 fun i hi ↦ by simp [σ, hi],
    hg (σ p).1 p.2 fun i hi ↦ by simp [σ, hi]]

end ClearRows
