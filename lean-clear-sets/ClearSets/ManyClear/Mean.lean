module

public import ClearSets.Basic
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Means over the choices

`mean μ f` is the mean of `f x` if the label `x i` of each row `i` has the law `μ i`, independently.

* `mean_mul_mean`: functions of disjoint sets of rows are independent.
* `mean_merge`: the labels of the rows outside a set may be drawn again.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The mean of a function of the choice. -/
noncomputable def mean (μ : I → V → ℝ) (f : (I → V) → ℝ) : ℝ :=
  ∑ x : I → V, (∏ i, μ i (x i)) * f x

/-- Each row has a probability distribution on the labels. -/
structure Law (μ : I → V → ℝ) : Prop where
  nonneg : ∀ i v, 0 ≤ μ i v
  sum_one : ∀ i, ∑ v, μ i v = 1

lemma System.law {μ : I → V → ℝ} {G : SimpleGraph (I × V)} (h : System μ G) : Law μ :=
  ⟨h.nonneg, h.sum_one⟩

variable {μ : I → V → ℝ}

lemma mean_mul_left (a : ℝ) (f : (I → V) → ℝ) : mean μ (fun x ↦ a * f x) = a * mean μ f := by
  simp only [mean, mul_sum, mul_left_comm]

lemma mean_add (f g : (I → V) → ℝ) : mean μ (fun x ↦ f x + g x) = mean μ f + mean μ g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_sub (f g : (I → V) → ℝ) : mean μ (fun x ↦ f x - g x) = mean μ f - mean μ g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → (I → V) → ℝ) :
    mean μ (fun x ↦ ∑ k ∈ s, f k x) = ∑ k ∈ s, mean μ (f k) := by
  simp only [mean, mul_sum]
  exact sum_comm

variable (h : Law μ)
include h

lemma mean_const (a : ℝ) : mean μ (fun _ ↦ a) = a := by
  have h1 : ∑ x : I → V, ∏ i, μ i (x i) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    simp [h.sum_one]
  rw [mean, ← sum_mul, h1, one_mul]

lemma mean_mono {f g : (I → V) → ℝ} (hfg : ∀ x, (∀ i, μ i (x i) ≠ 0) → f x ≤ g x) :
    mean μ f ≤ mean μ g := by
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hx : ∀ i, μ i (x i) ≠ 0
  · exact mul_le_mul_of_nonneg_left (hfg x hx) (prod_nonneg fun i _ ↦ h.nonneg i _)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h1 : ∏ j, μ j (x j) = 0 := prod_eq_zero (mem_univ i) hi
    simp [h1]

lemma mean_nonneg {f : (I → V) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean μ f :=
  sum_nonneg fun x _ ↦ mul_nonneg (prod_nonneg fun i _ ↦ h.nonneg i _) (hf x)

/-- The labels of the rows outside `s` may be drawn again. -/
lemma mean_merge (s : Finset I) (f : (I → V) → ℝ) :
    mean μ f = mean μ fun x ↦ mean μ fun y ↦ f (s.piecewise x y) := by
  let m (x y : I → V) : I → V := s.piecewise x y
  have inv : Involutive fun p : (I → V) × (I → V) ↦ (m p.1 p.2, m p.2 p.1) := fun p ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    by_cases hi : i ∈ s <;> simp [m, hi]
  have weight (x y : I → V) : (∏ i, μ i (m x y i)) * ∏ i, μ i (m y x i) =
      (∏ i, μ i (x i)) * ∏ i, μ i (y i) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ s <;> simp [m, hi, mul_comm]
  have h1 : mean μ f = ∑ p : (I → V) × (I → V),
      (∏ i, μ i (p.1 i)) * (∏ i, μ i (p.2 i)) * f p.1 := by
    have h2 := mean_const h 1
    simp only [mean, mul_one] at h2
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, h2, mul_one]
  rw [h1, ← Equiv.sum_comp (inv.toPerm _), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [mean, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [Involutive.coe_toPerm, weight]
  ring

/-- **Independence.** -/
lemma mean_mul_mean (s : Finset I) {f g : (I → V) → ℝ} (hf : DependsOn f (s : Set I))
    (hg : DependsOn g (s : Set I)ᶜ) : mean μ (fun x ↦ f x * g x) = mean μ f * mean μ g := by
  rw [mean_merge h s, mul_comm (mean μ f), ← mean_mul_left]
  refine congrArg _ (funext fun x ↦ ?_)
  have e (y : I → V) : f (s.piecewise x y) * g (s.piecewise x y) = f x * g y := by
    rw [hf fun i hi ↦ piecewise_eq_of_mem s x y (mem_coe.mp hi),
      hg fun i hi ↦ piecewise_eq_of_notMem s x y hi]
  simp only [e]
  rw [mean_mul_left, mul_comm]

/-- The label of the row `i` may be drawn first. -/
lemma mean_row (i : I) (f : (I → V) → ℝ) :
    mean μ f = ∑ v, μ i v * mean μ fun x ↦ f (update x i v) := by
  have h1 (x y : I → V) : ({i} : Finset I).piecewise x y = update y i (x i) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  have h2 (F : V → ℝ) : mean μ (fun x ↦ F (x i)) = ∑ v, μ i v * F v := by
    have h3 (x : I → V) : F (x i) = ∑ v, F v * if x i = v then 1 else 0 := by simp
    simp only [h3]
    rw [mean_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [mean_mul_left, mul_comm]
    congr 1
    have h4 (x : I → V) : (∏ k, μ k (x k)) * (if x i = v then 1 else 0) =
        ∏ k, if k = i then (if x k = v then μ k (x k) else 0) else μ k (x k) := by
      by_cases hx : x i = v
      · rw [ite_eq_left hx, mul_one]
        refine prod_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i
        · subst hk
          simp [hx]
        · simp [hk]
      · rw [ite_eq_right hx, mul_zero]
        exact (prod_eq_zero (mem_univ i) (by simp [hx])).symm
    rw [mean, sum_congr rfl fun x _ ↦ h4 x, ← Fintype.piFinset_univ, ← prod_univ_sum
      (fun _ ↦ univ) fun k u ↦ if k = i then (if u = v then μ k u else 0) else μ k u,
      prod_eq_single i (fun k _ hk ↦ by simp [hk, h.sum_one]) (by simp)]
    simp
  rw [mean_merge h {i}]
  simp only [h1]
  exact h2 fun v ↦ mean μ fun y ↦ f (update y i v)

end ClearSets
