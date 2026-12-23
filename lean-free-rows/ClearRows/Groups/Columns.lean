module

public import ClearRows.Systems.Mean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of sums over independent columns

The labels `y k` of the arbitrary rows have the distributions `Q k`, and `p k j v` are given
numbers. The mean of the product of the sums `1 - ∑ k, p k j (y k)` over the elements `j` of a set
is computed by a recursion, if for each `k` at most two of the functions `p k j` are not zero.

* `mean_prod_insert`: the recursion.
* `neg_cov_le`: a lower bound for a covariance.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset Function

variable {J K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq J]

/-- One minus the sum of the numbers for the labels `y`. -/
def free (p : K → J → V → ℝ) (j : J) (y : K → V) : ℝ := 1 - ∑ k, p k j (y k)

/-- The mean of `p k j`. -/
def avg (Q : K → V → ℝ) (p : K → J → V → ℝ) (k : K) (j : J) : ℝ := ∑ v, Q k v * p k j v

/-- The covariance of `p k i` and `p k j`. -/
def cov (Q : K → V → ℝ) (p : K → J → V → ℝ) (k : K) (i j : J) : ℝ :=
  ∑ v, Q k v * (p k i v * p k j v) - avg Q p k i * avg Q p k j

/-- The mean of `free p j`. -/
def rest (Q : K → V → ℝ) (p : K → J → V → ℝ) (j : J) : ℝ := 1 - ∑ k, avg Q p k j

/-- The mean of the product over the set `s`. -/
def value (Q : K → V → ℝ) (p : K → J → V → ℝ) (s : Finset J) : ℝ :=
  mean Q fun y ↦ ∏ j ∈ s, free p j y

variable {Q : K → V → ℝ} {p : K → J → V → ℝ}

omit [Fintype K] [DecidableEq K] [DecidableEq J] in
/-- **A lower bound for the covariance** of two numbers in `[0, a]` and `[0, b]`. -/
lemma neg_cov_le (Q0 : ∀ k v, 0 ≤ Q k v) (Q1 : ∀ k, ∑ v, Q k v = 1) {k : K} {i j : J} {a b : ℝ}
    (hi0 : ∀ v, 0 ≤ p k i v) (hj0 : ∀ v, 0 ≤ p k j v) (hi : ∀ v, p k i v ≤ a)
    (hj : ∀ v, p k j v ≤ b) : -(4 * cov Q p k i j) ≤ a * b := by
  have h1 : 0 ≤ ∑ v, Q k v * (p k i v * p k j v) :=
    sum_nonneg fun v _ ↦ mul_nonneg (Q0 k v) (mul_nonneg (hi0 v) (hj0 v))
  have h2 : 0 ≤ ∑ v, Q k v * ((a - p k i v) * (b - p k j v)) :=
    sum_nonneg fun v _ ↦ mul_nonneg (Q0 k v)
      (mul_nonneg (sub_nonneg.mpr (hi v)) (sub_nonneg.mpr (hj v)))
  have h3 : ∑ v, Q k v * ((a - p k i v) * (b - p k j v)) =
      a * b - b * avg Q p k i - a * avg Q p k j + ∑ v, Q k v * (p k i v * p k j v) := by
    have : a * b = ∑ v, Q k v * (a * b) := by rw [← sum_mul, Q1, one_mul]
    rw [this, avg, avg, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [h3] at h2
  have x0 : 0 ≤ avg Q p k i := sum_nonneg fun v _ ↦ mul_nonneg (Q0 k v) (hi0 v)
  have y0 : 0 ≤ avg Q p k j := sum_nonneg fun v _ ↦ mul_nonneg (Q0 k v) (hj0 v)
  have x1 : avg Q p k i ≤ a := by
    calc avg Q p k i ≤ ∑ v, Q k v * a :=
          sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hi v) (Q0 k v)
      _ = a := by rw [← sum_mul, Q1, one_mul]
  have y1 : avg Q p k j ≤ b := by
    calc avg Q p k j ≤ ∑ v, Q k v * b :=
          sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hj v) (Q0 k v)
      _ = b := by rw [← sum_mul, Q1, one_mul]
  unfold cov
  generalize avg Q p k i = x at *
  generalize avg Q p k j = y at *
  rcases le_or_gt (4 * (x * y)) (a * b) with h | h
  · linarith
  suffices 4 * ((a - x) * (b - y)) ≤ a * b by linarith
  by_contra! h'
  have hab : 0 ≤ a * b := mul_nonneg (x0.trans x1) (y0.trans y1)
  have h4 := mul_lt_mul'' h h' hab hab
  have h5 : 4 * (x * (a - x)) ≤ a * a := by linarith [mul_self_nonneg (a - 2 * x)]
  have h6 : 4 * (y * (b - y)) ≤ b * b := by linarith [mul_self_nonneg (b - 2 * y)]
  have h7 := mul_le_mul h5 h6
    (mul_nonneg (by norm_num) (mul_nonneg y0 (sub_nonneg.mpr y1))) (mul_self_nonneg a)
  linarith

/-- The function does not depend on the label `y k`. -/
def Free (k : K) (f : (K → V) → ℝ) : Prop := ∀ y v, f (update y k v) = f y

omit [Fintype V] [DecidableEq J] in
lemma free_update (j : J) (y : K → V) (k : K) (v : V) :
    free p j (update y k v) = free p j y + p k j (y k) - p k j v := by
  have h : ∑ l ∈ univ.erase k, p l j (update y k v l) = ∑ l ∈ univ.erase k, p l j (y l) :=
    sum_congr rfl fun l hl ↦ by rw [update_of_ne (ne_of_mem_erase hl)]
  rw [free, free, ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k), h,
    update_self]
  ring

/-- A function of one label times a function that does not depend on it. -/
lemma mean_mul_free (Q1 : ∀ k, ∑ v, Q k v = 1) {k : K} (g : V → ℝ) {f : (K → V) → ℝ}
    (hf : Free k f) : mean Q (fun y ↦ g (y k) * f y) = (∑ v, Q k v * g v) * mean Q f := by
  rw [mean_update Q1 k]
  simp only [hf _ _, update_self, ← mul_assoc, ← sum_mul]
  simp only [mean, mul_sum, mul_left_comm]

/-- One column. -/
lemma mean_column (Q1 : ∀ k, ∑ v, Q k v = 1) {t : Finset J} {i : J} {k : K}
    (two : ∀ j ∈ t, ∀ l ∈ t, j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0) :
    mean Q (fun y ↦ (p k i (y k) - avg Q p k i) * ∏ j ∈ t, free p j y) =
      -∑ j ∈ t, cov Q p k i j * value Q p (t.erase j) := by
  have cov_zero {j : J} (h : p k i = 0 ∨ p k j = 0) : cov Q p k i j = 0 := by
    rcases h with h | h <;> simp [cov, avg, h]
  have zero (i : J) : ∑ v, Q k v * (p k i v - avg Q p k i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Q1, one_mul]
    exact sub_self _
  have indep {s : Finset J} (h : ∀ j ∈ s, p k j = 0) :
      Free k fun y : K → V ↦ ∏ j ∈ s, free p j y := fun y v ↦
    prod_congr rfl fun j hj ↦ by simp [free_update, h j hj]
  by_cases hi : p k i = 0
  · rw [sum_eq_zero fun j _ ↦ by rw [cov_zero (.inl hi), zero_mul]]
    simp [avg, hi, mean]
  by_cases h : ∃ j ∈ t, p k j ≠ 0
  · obtain ⟨j, hj, hkj⟩ := h
    have others (l : J) (hl : l ∈ t.erase j) : p k l = 0 :=
      ((two j hj l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm).resolve_left hi).resolve_left
        hkj
    rw [sum_eq_single_of_mem j hj fun l hl hlj ↦ by
      rw [cov_zero (.inr (others l (mem_erase.mpr ⟨hlj, hl⟩))), zero_mul]]
    have h1 : Free k fun y ↦ (free p j y + (p k j (y k) - avg Q p k j)) *
        ∏ l ∈ t.erase j, free p l y := fun y v ↦ by
      have := indep others y v
      dsimp only at this ⊢
      rw [this, free_update, update_self]
      ring
    have e (y : K → V) : (p k i (y k) - avg Q p k i) * ∏ j ∈ t, free p j y =
        (p k i (y k) - avg Q p k i) * ((free p j y + (p k j (y k) - avg Q p k j)) *
          ∏ l ∈ t.erase j, free p l y) -
        (p k i (y k) - avg Q p k i) * (p k j (y k) - avg Q p k j) *
          ∏ l ∈ t.erase j, free p l y := by
      rw [← mul_prod_erase t _ hj]
      ring
    simp only [e]
    rw [mean_sub, mean_mul_free Q1 (fun v ↦ p k i v - avg Q p k i) h1, zero, zero_mul, zero_sub,
      mean_mul_free Q1 (fun v ↦ (p k i v - avg Q p k i) * (p k j v - avg Q p k j)) (indep others)]
    congr 2
    have e2 (v : V) : Q k v * ((p k i v - avg Q p k i) * (p k j v - avg Q p k j)) =
        Q k v * (p k i v * p k j v) - Q k v * p k i v * avg Q p k j -
          avg Q p k i * (Q k v * (p k j v - avg Q p k j)) := by ring
    simp only [e2, sum_sub_distrib, ← mul_sum, zero, ← sum_mul]
    rw [mul_zero, sub_zero]
    rfl
  · push Not at h
    rw [mean_mul_free Q1 (fun v ↦ p k i v - avg Q p k i) (indep h), zero, zero_mul,
      sum_eq_zero fun j hj ↦ by rw [cov_zero (.inr (h j hj)), zero_mul], neg_zero]

/-- **The recursion.** -/
theorem mean_prod_insert (Q1 : ∀ k, ∑ v, Q k v = 1) {t : Finset J} {i : J} (hi : i ∉ t)
    (two : ∀ k, ∀ j ∈ t, ∀ l ∈ t, j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0) :
    value Q p (insert i t) = rest Q p i * value Q p t +
      ∑ j ∈ t, (∑ k, cov Q p k i j) * value Q p (t.erase j) := by
  have e (y : K → V) : ∏ j ∈ insert i t, free p j y = rest Q p i * ∏ j ∈ t, free p j y -
      ∑ k, (p k i (y k) - avg Q p k i) * ∏ j ∈ t, free p j y := by
    rw [prod_insert hi, ← sum_mul, sum_sub_distrib, free, rest]
    ring
  have h : mean Q (fun y ↦ rest Q p i * ∏ j ∈ t, free p j y) = rest Q p i * value Q p t := by
    simp only [value, mean, mul_sum, mul_left_comm]
  rw [value]
  simp only [e, mean_sub, mean_sum, h, mean_column Q1 (two _), sum_neg_distrib, sub_neg_eq_add,
    sum_mul]
  rw [sum_comm]

omit [DecidableEq J] in
lemma value_empty (Q1 : ∀ k, ∑ v, Q k v = 1) : value Q p ∅ = 1 := by
  simp [value, mean_const Q1]

/-! ### The conditions -/

/-- The number `p k j v` is the weight of the labels of the simple row `j` that are in conflict with
the label `v` of the arbitrary row `k`, and `w k j` is the weight of the labels of row `j` that have
conflicts with row `k`. -/
structure Columns [Fintype J] (Q : K → V → ℝ) (p : K → J → V → ℝ) (w : K → J → ℝ) : Prop where
  prob_nonneg : ∀ k v, 0 ≤ Q k v
  sum_prob : ∀ k, ∑ v, Q k v = 1
  nonneg : ∀ k j v, 0 ≤ p k j v
  le_weight : ∀ k j v, p k j v ≤ w k j
  half : ∀ k v, ∑ j, p k j v ≤ 1 / 2
  avg_le : ∀ k j, avg Q p k j ≤ w k j / 2
  sum_weight : ∀ j, ∑ k, w k j ≤ 1

namespace Columns

variable [Fintype J] {w : K → J → ℝ} (h : Columns Q p w)
include h

omit [DecidableEq K] [DecidableEq J] in
lemma le_half (k : K) (j : J) (v : V) : p k j v ≤ 1 / 2 :=
  (single_le_sum (f := fun j ↦ p k j v) (fun j _ ↦ h.nonneg k j v) (mem_univ j)).trans (h.half k v)

omit [DecidableEq K] [DecidableEq J] in
lemma avg_nonneg (k : K) (j : J) : 0 ≤ avg Q p k j :=
  sum_nonneg fun v _ ↦ mul_nonneg (h.prob_nonneg k v) (h.nonneg k j v)

omit [DecidableEq K] [DecidableEq J] in
lemma weight_nonneg (k : K) (j : J) : 0 ≤ w k j := by linarith [h.avg_nonneg k j, h.avg_le k j]

omit [DecidableEq K] [DecidableEq J] in
lemma half_le_rest (j : J) : 1 / 2 ≤ rest Q p j := by
  have := sum_le_sum fun k (_ : k ∈ univ) ↦ h.avg_le k j
  rw [← sum_div] at this
  unfold rest
  linarith [h.sum_weight j]

omit [DecidableEq K] [DecidableEq J] in
lemma neg_cov_le (k : K) (i j : J) :
    -(4 * cov Q p k i j) ≤ min (w k i) (1 / 2) * min (w k j) (1 / 2) :=
  Groups.neg_cov_le h.prob_nonneg h.sum_prob (h.nonneg k i) (h.nonneg k j)
    (fun v ↦ le_min (h.le_weight k i v) (h.le_half k i v))
    (fun v ↦ le_min (h.le_weight k j v) (h.le_half k j v))

end Columns

end ClearRows.Groups
