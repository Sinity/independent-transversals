import Weight.FreeProductDominant

/-!
# Avoiding a set of marks in a weighted system of rows

The two estimates on the freed graph are `Weight.free_product` and
`Weight.free_product_dominant`. This file transfers them to the original
denominator, with all original rows in the quadratic correction.
-/

open Finset FreeLabel Neutral
open scoped Classical
noncomputable section

namespace Weight.FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {H : SimpleGraph (Σ i, L i)} {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
  {z : ℝ} {A J : Finset R} {b : R → ℝ}

/-- Avoidance in the graph before the marks were freed. -/
def avoidance (H : SimpleGraph (Σ i, L i)) (N : Set (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (z : ℝ) (A : Finset R) :=
  Y H N μ z A / FreeLabel.count H μ (fun _ => z) A

/-- No sign condition on the proposed lower bound is needed. -/
theorem descend (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    {c : ℝ} (hc : c * Q H N μ z A ≤ Y H N μ z A) :
    c ≤ avoidance H N μ z A := by
  have hp : 0 < FreeLabel.count H μ (fun _ => z) A := count_pos hm (fun _ => hz) _
  rw [avoidance, le_div_iff₀ hp]
  rcases le_total c 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hp.le).trans
      (count_pos (off_nonneg hm N) (fun _ => hz) A).le
  · exact (mul_le_mul_of_nonneg_left (count_le_strip hm (fun _ => hz.le) N) h).trans hc

theorem diffuse (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hr : ∀ i ∈ A, Row H N μ z A b i) :
    Real.exp (-(∑ i ∈ A, price z (mark N μ i) (b i))) ≤ avoidance H N μ z A :=
  descend hm hz (free_product hm hz hr)

/-- K contains all original squares outside i. Only the price sum
is restricted to surviving secondary rows. -/
theorem dominant (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hr : ∀ j ∈ A, Row H N μ z A b j) {i : R} (hi : i ∈ A)
    {M c : ℝ} (hM : ∑ j ∈ A.erase i, price z (mark N μ j) (b j) ≤ M)
    (hc : 0 ≤ c) (hs : ∑ j, mark N μ j ≤ 1)
    (hlog : ∀ j, j ≠ i → Real.log (1+mark N μ j/z) ≤ c*mark N μ j - 4*(mark N μ j)^2) :
    let u := mark N μ i
    let w := z / (z+u)
    let K := ∑ j ∈ univ.erase i, (mark N μ j)^2
    w*Real.exp (-M) + (alpha z u (b i)-w)*Real.exp (-(c*(1-u)))*(1+4*K) ≤
      avoidance H N μ z A :=
  descend hm hz (free_product_dominant hm hz hr hi hM
    (log_sum_le (A := A) (mark_nonneg hm N) hz hc hs hlog)
    (sum_nonneg fun _ _ => sq_nonneg _))

/-- Empty sets and zero buckets cost exactly nothing. -/
theorem Y_eq_Q_of_zero (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (h0 : ∀ i ∈ A, mark N μ i = 0) : Y H N μ z A = Q H N μ z A := by
  have he : avoid (L := L) (mark N μ) z A = fun _ => 1 := by
    funext x
    have e : X (mark N μ) z A x = 0 := sum_eq_zero fun i hi => by simp [h0 i hi]
    simp [avoid, e]
  rw [← pool_avoid_all hm hz, he, pool_const, one_mul]

/-- Exact answer when all surviving marks are confined to one row. -/
theorem Y_single (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A)
    (h0 : ∀ j ∈ A.erase i, mark N μ j = 0) :
    Y H N μ z A = Q H N μ z A - mark N μ i * Q H N μ z (A.erase i) := by
  have he : avoid (L := L) (mark N μ) z A = W z (mark N μ i) i := by
    funext x
    rw [avoid_prod hm hz, ← prod_erase_mul _ _ hi,
      prod_eq_one (fun j hj => by simp [W, h0 j hj, hz.ne']), one_mul]
  rw [← pool_avoid_all hm hz, he, pool_W hm hz hi]

/-- If the entire load is in row i, all secondary masses vanish,
including those in rows absent from A. -/
theorem unit_bucket (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A)
    (hs : ∑ j, mark N μ j ≤ 1) (hu : mark N μ i = 1) :
    (∑ j ∈ univ.erase i, (mark N μ j)^2) = 0 ∧
    Y H N μ z A = Q H N μ z A - Q H N μ z (A.erase i) := by
  have h0 (j : R) (hj : j ∈ univ.erase i) : mark N μ j = 0 := by
    have hk := single_le_sum (f := mark N μ) (fun k _ => mark_nonneg hm N k) hj
    have he := sum_erase_add univ (mark N μ) (mem_univ i)
    linarith [mark_nonneg hm N j]
  refine ⟨sum_eq_zero fun j hj => by rw [h0 j hj]; norm_num, ?_⟩
  rw [Y_single hm hz hi (fun j hj => h0 j
    (mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩)), hu, one_mul]

/-- For J ⊆ A, the vacancy formulation is exactly the choice count
after turning off the marks of J alone in the freed graph. -/
theorem partialY_eq_count (hJ : J ⊆ A) :
    partialY H N μ z A J =
      FreeLabel.count (strip H N) (off {v | v ∈ N ∧ v.1 ∈ J} μ) (fun _ => z) A := by
  let S := {v | v ∈ N ∧ v.1 ∈ J}
  have hoff : off N (off S μ) = off N μ := by
    funext v
    by_cases h : v ∈ N <;> simp [off, S, h]
  have hmark (i : R) : mark N (off S μ) i = if i ∈ J then 0 else mark N μ i := by
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, mark]
      exact sum_eq_zero fun a _ => by
        by_cases h : (⟨i,a⟩ : Σ r, L r) ∈ N <;> simp [off, S, h, hi]
    · simp [mark, off, S, hi]
  change _ = FreeLabel.count (strip H N) (off S μ) (fun _ => z) A
  rw [count_isolated N, hoff, count_strip_off]
  unfold partialY FreeLabel.count total
  refine sum_congr rfl fun x _ => ?_
  by_cases hc : Compatible H x
  · rw [ite_eq_left hc, ite_eq_left hc, mul_one, mul_one]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J
    · cases x i <;> simp [factor, hmark, hi, hJ hi]
    · cases x i <;> by_cases ha : i ∈ A <;> simp [factor, hmark, hi, ha]
  · simp [hc]

theorem partialY_single (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A) :
    partialY H N μ z A {i} =
      Q H N μ z A - mark N μ i * Q H N μ z (A.erase i) := by
  have he : avoid (L := L) (mark N μ) z {i} = W z (mark N μ i) i := by
    funext x
    rw [avoid_prod hm hz, prod_singleton]
  rw [← pool_avoid hm hz (singleton_subset_iff.mpr hi), he, pool_W hm hz hi]

/-- At positive marked mass the row contract is equivalent to the
single-row avoidance inequality, given a positive denominator. -/
theorem row_iff (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A)
    (hu : 0 < mark N μ i) (hd : 0 < den z (mark N μ i) (b i)) :
    Row H N μ z A b i ↔
      alpha z (mark N μ i) (b i) * Q H N μ z A ≤ partialY H N μ z A {i} := by
  rw [partialY_single hm hz hi, ← pool_W hm hz hi]
  refine ⟨alpha_le_pool_W hm hz hi, fun h => ⟨hd, ?_⟩⟩
  rw [pool_W hm hz hi, alpha, div_mul_eq_mul_div, div_le_iff₀ hd] at h
  apply (mul_le_mul_iff_right₀ hu).mp
  unfold den at *
  linarith

/-- At zero marked mass the price is zero for every b. Use b = 0
to get the row contract for free, without a lower bound on the children. -/
theorem Row.zero (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) {i : R} (hi : i ∈ A)
    (hu : mark N μ i = 0) (hb : b i = 0) : Row H N μ z A b i := by
  refine Row.of_sum hi (by simp [den, hu, hb, hz]) ?_
  rw [hb, mul_zero, zero_mul]
  exact sum_nonneg fun a _ => mul_nonneg (off_nonneg hm N _)
    (count_pos (off_nonneg hm _) (fun _ => hz) _).le

theorem Y_le_count (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z) :
    Y H N μ z A ≤ FreeLabel.count H μ (fun _ => z) A := by
  unfold Y FreeLabel.count total
  refine sum_le_sum fun x _ => ?_
  by_cases hc : Compatible H x
  · rw [ite_eq_left hc, ite_eq_left hc, mul_one, mul_one]
    refine prod_le_prod₀ ?_ ?_
    · intro i _
      cases x i <;> simp only [factor] <;> split <;>
        first | exact hz.le | exact zero_le_one | exact off_nonneg hm _ _ | exact le_rfl
    · intro i _
      cases x i <;> simp only [factor] <;> split <;>
        first | exact off_le hm _ _ | exact le_rfl
  · simp [hc]

theorem avoidance_zero (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (h0 : ∀ i ∈ A, mark N μ i = 0) : avoidance H N μ z A = 1 := by
  apply le_antisymm
  · exact (div_le_one (count_pos hm (fun _ => hz) A)).mpr (Y_le_count hm hz)
  · exact descend hm hz (by rw [one_mul, Y_eq_Q_of_zero hm hz h0])

/-- Convert marginal avoidance bounds to row contracts. Zero buckets need
no hypotheses. Prices are unchanged, as are all positive-bucket inputs. -/
theorem rows_of_marginals (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (h : ∀ i ∈ A, 0 < mark N μ i →
      0 < den z (mark N μ i) (b i) ∧
      alpha z (mark N μ i) (b i) * Q H N μ z A ≤ partialY H N μ z A {i}) :
    ∃ b' : R → ℝ, (∀ i ∈ A, Row H N μ z A b' i) ∧
      (∀ i, price z (mark N μ i) (b' i) = price z (mark N μ i) (b i)) ∧
      (∀ i, 0 < mark N μ i → b' i = b i) := by
  let b' := fun i => if mark N μ i = 0 then 0 else b i
  have he (i : R) (hu : 0 < mark N μ i) : b' i = b i := ite_eq_right hu.ne'
  refine ⟨b', ?_, ?_, he⟩
  · intro i hi
    rcases (mark_nonneg hm N i).eq_or_lt with hu | hu
    · exact Row.zero hm hz hi hu.symm (ite_eq_left hu.symm)
    · have hp := h i hi hu
      exact (row_iff hm hz hi hu (by rw [he i hu]; exact hp.1)).mpr (by rw [he i hu]; exact hp.2)
  · intro i
    rcases (mark_nonneg hm N i).eq_or_lt with hu | hu
    · simp [← hu]
    · rw [he i hu]

theorem diffuse_of_marginals (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (h : ∀ i ∈ A, 0 < mark N μ i →
      0 < den z (mark N μ i) (b i) ∧
      alpha z (mark N μ i) (b i) * Q H N μ z A ≤ partialY H N μ z A {i}) :
    Real.exp (-(∑ i ∈ A, price z (mark N μ i) (b i))) ≤ avoidance H N μ z A := by
  obtain ⟨b', hr, hp, _⟩ := rows_of_marginals hm hz h
  simpa only [hp] using diffuse hm hz hr

theorem dominant_of_marginals (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (h : ∀ i ∈ A, 0 < mark N μ i →
      0 < den z (mark N μ i) (b i) ∧
      alpha z (mark N μ i) (b i) * Q H N μ z A ≤ partialY H N μ z A {i})
    {i : R} (hi : i ∈ A) (hu : 0 < mark N μ i)
    {M c : ℝ} (hM : ∑ j ∈ A.erase i, price z (mark N μ j) (b j) ≤ M)
    (hc : 0 ≤ c) (hs : ∑ j, mark N μ j ≤ 1)
    (hlog : ∀ j, j ≠ i → Real.log (1+mark N μ j/z) ≤ c*mark N μ j - 4*(mark N μ j)^2) :
    let u := mark N μ i
    let w := z / (z+u)
    let K := ∑ j ∈ univ.erase i, (mark N μ j)^2
    w*Real.exp (-M) + (alpha z u (b i)-w)*Real.exp (-(c*(1-u)))*(1+4*K) ≤
      avoidance H N μ z A := by
  obtain ⟨b', hr, hp, he⟩ := rows_of_marginals hm hz h
  have hM' : ∑ j ∈ A.erase i, price z (mark N μ j) (b' j) ≤ M := by
    simpa only [hp] using hM
  simpa only [he i hu] using dominant hm hz hr hi hM' hc hs hlog

end Weight.FreeProduct
