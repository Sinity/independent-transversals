import Weight.FreeProductBasic

/-! # The conditional product and its exponential lower bound -/

open Finset FreeLabel Neutral
open scoped Classical
noncomputable section

namespace Weight.FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {H : SimpleGraph (Σ i, L i)} {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
  {z : ℝ} {A J : Finset R} {b : R → ℝ}

def avoid (u : R → ℝ) (z : ℝ) (J : Finset R) (x : ∀ i, Option (L i)) : ℝ :=
  Real.exp (-X u z J x)

/-- Row factor of the conditional product. -/
def W (z u : ℝ) (i : R) (x : ∀ i, Option (L i)) : ℝ :=
  if x i = none then z/(z+u) else 1

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem W_eq {u : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (i : R) (x : ∀ i, Option (L i)) :
    Real.exp (-(Real.log (1+u/z) * vacant i x)) = W z u i x := by
  by_cases h : x i = none
  · rw [vacant, W, ite_eq_left h, ite_eq_left h, mul_one, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  · simp [vacant, W, h]

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem W_lower {u : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (i : R) (x : ∀ i, Option (L i)) :
    z/(z+u) ≤ W z u i x := by
  unfold W
  split
  · exact le_rfl
  · exact (div_le_one (by positivity)).mpr (by linarith)

omit [Fintype R] in
theorem avoid_prod (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) (x : ∀ i, Option (L i)) :
    avoid (mark N μ) z J x = ∏ i ∈ J, W z (mark N μ i) i x := by
  rw [avoid, X, ← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun i _ => W_eq hz (mark_nonneg hm N i) i x

/-- Decrease vacancy to z on J. This is the weighted sum avoiding marks
on J after all marks in A have been freed. -/
def partialY (H : SimpleGraph (Σ i, L i)) (N : Set (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (z : ℝ) (A J : Finset R) :=
  FreeLabel.count H (off N μ) (fun i => if i ∈ A \ J then z + mark N μ i else z) A

theorem pool_avoid (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) (hJ : J ⊆ A) :
    pool H N μ z A (avoid (mark N μ) z J) = partialY H N μ z A J := by
  unfold pool partialY FreeLabel.count total
  refine sum_congr rfl fun x _ => ?_
  by_cases hc : Compatible H x
  · rw [ite_eq_left hc, ite_eq_left hc, mul_one, avoid_prod hm hz]
    have hj : J = univ.filter (fun i => i ∈ J) := by ext; simp
    rw [hj, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J
    · have hp := add_pos_of_pos_of_nonneg hz (mark_nonneg hm N i)
      cases h : x i <;> simp [factor, W, h, hi, hJ hi, mul_div_cancel₀ _ hp.ne']
    · cases h : x i <;> by_cases ha : i ∈ A <;> simp [factor, hi, ha]
  · simp [hc]

theorem pool_avoid_all (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) :
    pool H N μ z A (avoid (mark N μ) z A) = Y H N μ z A := by
  rw [pool_avoid hm hz (Subset.refl A)]
  simp [partialY, Y]

/-- Jensen by a tangent at an upper bound for the mean. -/
theorem pool_exp (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    {f : (∀ i, Option (L i)) → ℝ} {M : ℝ}
    (h : pool H N μ z A f ≤ M * Q H N μ z A) :
    Real.exp (-M) * Q H N μ z A ≤ pool H N μ z A (fun x => Real.exp (-f x)) := by
  have ht (x : ∀ i, Option (L i)) :
      Real.exp (-M) * ((1+M) - f x) ≤ Real.exp (-f x) := by
    rw [show (1+M) - f x = (M-f x)+1 by ring]
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show -M + (M - f x) = -f x by ring]
  refine le_trans ?_ (pool_mono hm hz ht)
  rw [pool, total_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change _ ≤ pool H N μ z A (fun x => (1+M) - f x)
  rw [pool_sub (fun _ => 1+M) f, pool_const]
  linarith

theorem exp_le_partialY (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) (hJ : J ⊆ A)
    (hr : ∀ i ∈ J, Row H N μ z A b i) {M : ℝ}
    (hM : ∑ i ∈ J, price z (mark N μ i) (b i) ≤ M) :
    Real.exp (-M) * Q H N μ z A ≤ partialY H N μ z A J := by
  rw [← pool_avoid hm hz hJ]
  exact pool_exp hm hz ((pool_X_le hm hz hJ hr).trans
    (mul_le_mul_of_nonneg_right hM (Q_pos hm hz).le))

end Weight.FreeProduct

namespace Weight
open FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {H : SimpleGraph (Σ i, L i)} {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
  {z : ℝ} {A : Finset R} {b : R → ℝ}

/-- The diffuse estimate, including empty row sets and zero buckets. -/
theorem free_product (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hr : ∀ i ∈ A, Row H N μ z A b i) :
    Real.exp (-(∑ i ∈ A, price z (mark N μ i) (b i))) * Q H N μ z A ≤ Y H N μ z A := by
  rw [← pool_avoid_all hm hz]
  exact pool_exp hm hz (pool_X_le hm hz (Subset.refl A) hr)

end Weight
