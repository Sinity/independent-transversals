import Weight.FreeProductSum

/-!
# Retaining the extra avoidance of one row

Only the constant part of that row's factor needs a mean bound on the
other rows. The excess can be multiplied by any pointwise lower bound.
-/

open Finset FreeLabel Neutral
open scoped Classical
noncomputable section

namespace Weight.FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {H : SimpleGraph (Σ i, L i)} {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
  {z : ℝ} {A J : Finset R} {b : R → ℝ}

theorem pool_W (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A) :
    pool H N μ z A (W z (mark N μ i) i) =
      Q H N μ z A - mark N μ i * Q H N μ z (A.erase i) := by
  have hp := add_pos_of_pos_of_nonneg hz (mark_nonneg hm N i)
  have he : W z (mark N μ i) i (L := L) =
      fun x => 1 - (mark N μ i / (z+mark N μ i)) * vacant i x := by
    funext x
    by_cases h : x i = none
    · simp [W, vacant, h]
      field_simp
      ring
    · simp [W, vacant, h]
  rw [he, pool_sub (fun _ => 1) (fun x => (mark N μ i / (z+mark N μ i)) * vacant i x),
    pool_const, one_mul, pool, total_const_mul]
  congr 1
  change _ * pool H N μ z A (vacant i) = _
  rw [pool_vacant hi, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

theorem alpha_le_pool_W (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A)
    (hr : Row H N μ z A b i) :
    alpha z (mark N μ i) (b i) * Q H N μ z A ≤ pool H N μ z A (W z (mark N μ i) i) := by
  rw [pool_W hm hz hi, alpha, div_mul_eq_mul_div, div_le_iff₀ hr.1]
  have h := mul_le_mul_of_nonneg_left hr.2 (mark_nonneg hm N i)
  unfold den at *
  linarith

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem X_le_sum {u : R → ℝ} (hu : ∀ i, 0 ≤ u i) (hz : 0 < z)
    (J : Finset R) (x : ∀ i, Option (L i)) :
    X u z J x ≤ ∑ j ∈ J, Real.log (1+u j/z) := by
  refine sum_le_sum fun i _ => mul_le_of_le_one_right
    (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (hu i) hz.le))) ?_
  unfold vacant
  split <;> norm_num

omit [Fintype R] [∀ i, Fintype (L i)] in
theorem X_le_mass {u : R → ℝ} (hu : ∀ i, 0 ≤ u i) (hz : 0 < z)
    (J : Finset R) (x : ∀ i, Option (L i)) :
    X u z J x ≤ (∑ j ∈ J, u j) / z := by
  refine (X_le_sum hu hz J x).trans ?_
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  have h := div_nonneg (hu i) hz.le
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u i / z by positivity)]

omit [∀ i, Fintype (L i)] in
/-- Use all original buckets in the quadratic saving, even outside A.
The scalar log comparison is an input. -/
theorem log_sum_le {u : R → ℝ} (hu : ∀ i, 0 ≤ u i) (hz : 0 < z)
    {i : R} {c : ℝ} (hc : 0 ≤ c) (hs : ∑ j, u j ≤ 1)
    (hlog : ∀ j, j ≠ i → Real.log (1+u j/z) ≤ c*u j - 4*(u j)^2) :
    ∑ j ∈ A.erase i, Real.log (1+u j/z) ≤
      c*(1-u i) - 4*(∑ j ∈ univ.erase i, (u j)^2) := by
  have he : ∑ j ∈ univ.erase i, u j ≤ 1 - u i := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ i)]
    exact hs
  calc
    _ ≤ ∑ j ∈ univ.erase i, Real.log (1+u j/z) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
        Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (hu j) hz.le)))
      exact fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩
    _ ≤ ∑ j ∈ univ.erase i, (c*u j - 4*(u j)^2) :=
      sum_le_sum fun j hj => hlog j (mem_erase.mp hj).1
    _ ≤ _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      linarith [mul_le_mul_of_nonneg_left he hc]

/-- Separate the constant part w from the nonnegative excess W-w. -/
theorem mixed (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hr : ∀ j ∈ A, Row H N μ z A b j) {i : R} (hi : i ∈ A)
    {M C : ℝ} (hM : ∑ j ∈ A.erase i, price z (mark N μ j) (b j) ≤ M)
    (hC : 0 ≤ C) (hpoint : ∀ x : ∀ j, Option (L j),
      C ≤ avoid (mark N μ) z (A.erase i) x) :
    let w := z / (z+mark N μ i)
    (w*Real.exp (-M) + (alpha z (mark N μ i) (b i)-w)*C) *
      Q H N μ z A ≤ Y H N μ z A := by
  intro w
  let V := avoid (L := L) (mark N μ) z (A.erase i)
  let U := W (L := L) z (mark N μ i) i
  have hw : 0 ≤ w := div_nonneg hz.le (add_nonneg hz.le (mark_nonneg hm N i))
  have hv : Real.exp (-M) * Q H N μ z A ≤ pool H N μ z A V :=
    pool_exp hm hz ((pool_X_le hm hz (erase_subset i A)
      (fun j hj => hr j (mem_of_mem_erase hj))).trans
      (mul_le_mul_of_nonneg_right hM (Q_pos hm hz).le))
  have hu : alpha z (mark N μ i) (b i) * Q H N μ z A ≤ pool H N μ z A U :=
    alpha_le_pool_W hm hz hi (hr i hi)
  have pt (x : ∀ j, Option (L j)) :
      w * V x + C * (U x - w) ≤ avoid (mark N μ) z A x := by
    have hu0 : w ≤ U x := W_lower hz (mark_nonneg hm N i) i x
    have he : avoid (mark N μ) z A x = V x * U x := by
      unfold V U
      rw [avoid_prod hm hz, avoid_prod hm hz, prod_erase_mul _ _ hi]
    rw [he]
    have hvc : C ≤ V x := hpoint x
    linarith [mul_le_mul_of_nonneg_right hvc (sub_nonneg.mpr hu0)]
  rw [← pool_avoid_all hm hz]
  refine le_trans ?_ (pool_mono hm hz pt)
  rw [pool, total_add, total_const_mul, total_const_mul]
  change _ ≤ w * pool H N μ z A V + C * pool H N μ z A (fun x => U x - w)
  rw [pool_sub U (fun _ => w), pool_const]
  linarith [mul_le_mul_of_nonneg_left hv hw, mul_le_mul_of_nonneg_left hu hC]

end Weight.FreeProduct

namespace Weight
open FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {H : SimpleGraph (Σ i, L i)} {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
  {z : ℝ} {A : Finset R} {b : R → ℝ}

/-- Dominant-row estimate with the quadratic correction. Neither the
distinguished mass nor the remaining mass has to be positive. -/
theorem free_product_dominant (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hr : ∀ j ∈ A, Row H N μ z A b j) {i : R} (hi : i ∈ A)
    {M P K : ℝ} (hM : ∑ j ∈ A.erase i, price z (mark N μ j) (b j) ≤ M)
    (hP : ∑ j ∈ A.erase i, Real.log (1+mark N μ j/z) ≤ P - 4*K)
    (hK : 0 ≤ K) :
    let w := z / (z+mark N μ i)
    (w*Real.exp (-M) + (alpha z (mark N μ i) (b i)-w)*Real.exp (-P)*(1+4*K)) *
      Q H N μ z A ≤ Y H N μ z A := by
  intro w
  rw [mul_assoc (alpha _ _ _ - w)]
  refine mixed hm hz hr hi hM (by positivity) ?_
  intro x
  have hx := (X_le_sum (mark_nonneg hm N) hz (A.erase i) x).trans hP
  calc
    _ ≤ Real.exp (-P) * Real.exp (4*K) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4*K)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, avoid, Real.exp_le_exp]
      linarith

end Weight
