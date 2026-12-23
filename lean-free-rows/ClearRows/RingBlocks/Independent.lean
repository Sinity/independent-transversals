module

public import ClearRows.NearRing.Mean
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Means of functions of different rows

* `mean_mul_mean`: functions of disjoint sets of rows are independent.
* `mean_mono`: only choices of positive weight matter.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] {q : I → V → ℝ}

lemma mean_add (f g : (I → V) → ℝ) : mean q (fun x ↦ f x + g x) = mean q f + mean q g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_mono (h0 : ∀ i u, 0 ≤ q i u) {f g : (I → V) → ℝ}
    (h : ∀ x, (∀ i, q i (x i) ≠ 0) → f x ≤ g x) : mean q f ≤ mean q g := by
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hx : ∀ i, q i (x i) ≠ 0
  · exact mul_le_mul_of_nonneg_left (h x hx) (prod_nonneg fun i _ ↦ h0 i _)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h1 : ∏ j, q j (x j) = 0 := prod_eq_zero (mem_univ i) hi
    simp [h1]

lemma mean_nonneg (h0 : ∀ i u, 0 ≤ q i u) {f : (I → V) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean q f :=
  sum_nonneg fun x _ ↦ mul_nonneg (prod_nonneg fun i _ ↦ h0 i _) (h x)

/-- **Independence.** -/
lemma mean_mul_mean (h : ∀ i, ∑ u, q i u = 1) (s : Finset I) {f g : (I → V) → ℝ}
    (hf : DependsOn f (s : Set I)) (hg : DependsOn g (s : Set I)ᶜ) :
    mean q (fun x ↦ f x * g x) = mean q f * mean q g := by
  let m (x y : I → V) : I → V := s.piecewise x y
  have inv : Involutive fun p : (I → V) × (I → V) ↦ (m p.1 p.2, m p.2 p.1) := fun p ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    by_cases hi : i ∈ s <;> simp [m, hi]
  have weight (x y : I → V) : (∏ i, q i (m x y i)) * ∏ i, q i (m y x i) =
      (∏ i, q i (x i)) * ∏ i, q i (y i) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s <;> simp [m, hi, mul_comm]
  have h1 : mean q (fun x ↦ f x * g x) = ∑ p : (I → V) × (I → V),
      (∏ i, q i (p.1 i)) * (∏ i, q i (p.2 i)) * (f p.1 * g p.1) := by
    have h2 := mean_one h
    simp only [mean, mul_one] at h2
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, h2, mul_one]
  rw [h1, ← Equiv.sum_comp (inv.toPerm _), mean, mean, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  have e1 : f (m x y) = f x := hf fun i hi ↦ by simp [m, mem_coe.mp hi]
  have e2 : g (m x y) = g y := hg fun i hi ↦ by
    have : i ∉ s := hi
    simp [m, this]
  simp only [Involutive.coe_toPerm, e1, e2, weight]
  ring

end ClearRows.RingBlocks
