import Activity.Expansion

/-!
# Weighted choices after freeing all marks

The measure is an unnormalized finite sum. Its graph can be the original
graph because the marked labels have zero mass after merging them into
the vacancy. Each row keeps its original index and fibre.
-/

open Finset FreeLabel Neutral
open scoped Classical
noncomputable section

namespace Weight.FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {H : SimpleGraph (Σ i, L i)} {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
  {z : ℝ} {A J : Finset R} {b : R → ℝ}

def den (z u b : ℝ) := z + u + (2-u)*b

def alpha (z u b : ℝ) := (z+(2-u)*b) / den z u b

/-- The whole charge for a row. The expression has no removable singularity at u = 0. -/
def price (z u b : ℝ) := (z+u)*Real.log (1+u/z) / den z u b

@[simp] theorem price_zero (z b : ℝ) : price z 0 b = 0 := by simp [price]

theorem price_eq {u : ℝ} (hu : 0 < u) (z b : ℝ) :
    price z u b = u * ((1+z/u)*Real.log (1+u/z) / den z u b) := by
  rw [price, ← mul_div_assoc, ← mul_assoc, mul_add, mul_div_cancel₀ _ hu.ne']
  ring

def Q (H : SimpleGraph (Σ i, L i)) (N : Set (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (z : ℝ) (A : Finset R) := FreeLabel.count (strip H N) μ (fun _ => z) A

def Y (H : SimpleGraph (Σ i, L i)) (N : Set (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (z : ℝ) (A : Finset R) := FreeLabel.count H (off N μ) (fun _ => z) A

/-- A lower bound on the row expansion, with no division by a marked mass. -/
def Row (H : SimpleGraph (Σ i, L i)) (N : Set (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (z : ℝ) (A : Finset R) (b : R → ℝ) (i : R) : Prop :=
  0 < den z (mark N μ i) (b i) ∧
  den z (mark N μ i) (b i) * Q H N μ z (A.erase i) ≤ Q H N μ z A

abbrev pool (H : SimpleGraph (Σ i, L i)) (N : Set (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (z : ℝ) (A : Finset R) :=
  total H (off N μ) (fun i => z + mark N μ i) A

theorem fold_Q : Q H N μ z A =
    FreeLabel.count H (off N μ) (fun i => z + mark N μ i) A := by
  rw [Q, count_isolated, count_strip_off]

theorem Q_pos (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) : 0 < Q H N μ z A :=
  count_pos hm (fun _ => hz) _

theorem pool_const (c : ℝ) : pool H N μ z A (fun _ => c) = c * Q H N μ z A := by
  rw [fold_Q, FreeLabel.count, ← total_const_mul]
  simp [pool]

theorem pool_mono (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    {f g : (∀ i, Option (L i)) → ℝ} (h : ∀ x, f x ≤ g x) :
    pool H N μ z A f ≤ pool H N μ z A g :=
  total_mono (off_nonneg hm N) (fun i => add_nonneg hz.le (mark_nonneg hm N i)) h

theorem pool_sub (f g : (∀ i, Option (L i)) → ℝ) :
    pool H N μ z A (fun x => f x - g x) = pool H N μ z A f - pool H N μ z A g := by
  simp only [pool, total, mul_sub, sum_sub_distrib]

def vacant (i : R) (x : ∀ i, Option (L i)) : ℝ := if x i = none then 1 else 0

def X (u : R → ℝ) (z : ℝ) (J : Finset R) (x : ∀ i, Option (L i)) : ℝ :=
  ∑ i ∈ J, Real.log (1+u i/z) * vacant i x

theorem pool_vacant {i : R} (hi : i ∈ A) :
    pool H N μ z A (vacant i) = (z+mark N μ i) * Q H N μ z (A.erase i) := by
  rw [pool, total_eq hi, fold_Q]
  simp [vacant, FreeLabel.count, total]

theorem pool_X (hJ : J ⊆ A) :
    pool H N μ z A (X (mark N μ) z J) =
      ∑ i ∈ J, Real.log (1+mark N μ i/z) *
        ((z+mark N μ i) * Q H N μ z (A.erase i)) := by
  unfold X pool
  rw [total_sum]
  exact sum_congr rfl fun i hi => congrArg (_ * ·) (pool_vacant (H := H) (N := N)
    (μ := μ) (z := z) (hJ hi))

theorem pool_X_le (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) (hJ : J ⊆ A)
    (hr : ∀ i ∈ J, Row H N μ z A b i) :
    pool H N μ z A (X (mark N μ) z J) ≤
      (∑ i ∈ J, price z (mark N μ i) (b i)) * Q H N μ z A := by
  rw [pool_X hJ, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := hr i hi
  have hp := Real.log_nonneg (show 1 ≤ 1 + mark N μ i/z from
    le_add_of_nonneg_right (div_nonneg (mark_nonneg hm N i) hz.le))
  have hu := add_pos_of_pos_of_nonneg hz (mark_nonneg hm N i)
  rw [price, div_mul_eq_mul_div, le_div_iff₀ h.1]
  convert mul_le_mul_of_nonneg_left h.2 (mul_nonneg hu.le hp) using 1
  ring

/-- Split the row without changing the masses or graph in the child denominator. -/
theorem Q_row {i : R} (hi : i ∈ A) :
    Q H N μ z A = (z+mark N μ i) * Q H N μ z (A.erase i) +
      ∑ a, off N μ ⟨i,a⟩ * FreeLabel.count (strip H N)
        (off (nbr (strip H N) ⟨i,a⟩) μ) (fun _ => z) (A.erase i) := by
  unfold Q
  rw [count_row hi, add_mul, add_assoc, mark, sum_mul, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (⟨i,a⟩ : Σ r, L r) ∈ N
  · simp [off, h, nbr_strip_of_mem h, off_empty]
  · simp [off, h]

/-- Supply the lower bound on just the unmarked children. -/
theorem Row.of_sum {i : R} (hi : i ∈ A) (hd : 0 < den z (mark N μ i) (b i))
    (h : (2-mark N μ i)*b i * Q H N μ z (A.erase i) ≤
      ∑ a, off N μ ⟨i,a⟩ * FreeLabel.count (strip H N)
        (off (nbr (strip H N) ⟨i,a⟩) μ) (fun _ => z) (A.erase i)) :
    Row H N μ z A b i := by
  refine ⟨hd, ?_⟩
  rw [Q_row hi, den, add_mul]
  exact add_le_add_right h _

end Weight.FreeProduct
