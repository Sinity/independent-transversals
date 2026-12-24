module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Mul
public import WeightedClasses.Capacity

/-!
# The loss of one column

A column with entries `p i` and sum `s` loses `cost s - ∑ i, cost (p i)`, and this is compared with
`s * log 2`. All bounds come term by term from the power series of `cost`.
-/

@[expose] public noncomputable section
open Finset Real PerfectRows
open scoped Classical
namespace WeightedClasses

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

theorem hasSum_cost {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    HasSum (fun k => coeff k * t ^ (k + 2)) (cost t) := hasSum_negMulLog h0 h1

theorem hasSum_col (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) :
    HasSum (fun k => coeff k * ((∑ i, p i) ^ (k + 2) - ∑ i, p i ^ (k + 2)))
      (cost (∑ i, p i) - ∑ i, cost (p i)) := by
  have one : ∀ i, p i ≤ 1 := fun i =>
    (single_le_sum (f := p) (fun i _ => hp i) (mem_univ i)).trans h1
  simp only [mul_sub, mul_sum]
  exact (hasSum_cost (sum_nonneg fun i _ => hp i) h1).sub
    (hasSum_sum fun i _ => hasSum_cost (hp i) (one i))

/-- A lower bound for the sum of the powers, if at most `r` entries are not zero. -/
theorem pow_sum_le (hp : ∀ i, 0 ≤ p i) {r : ℕ} (hr : #{i | p i ≠ 0} ≤ r) (k : ℕ) :
    (∑ i, p i) ^ (k + 2) ≤ (r : ℝ) ^ (k + 1) * ∑ i, p i ^ (k + 2) := by
  have e1 : ∑ i, p i = ∑ i with p i ≠ 0, p i := (sum_filter_ne_zero univ).symm
  have h2 := pow_sum_div_card_le_sum_pow (s := {i | p i ≠ 0}) (f := p) (fun i _ => hp i) (k + 1)
  have h3 : ∑ i with p i ≠ 0, p i ^ (k + 1 + 1) ≤ ∑ i, p i ^ (k + 2) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => pow_nonneg (hp i) _
  rcases Nat.eq_zero_or_pos #{i | p i ≠ 0} with h0 | h0
  · rw [e1, card_eq_zero.mp h0, sum_empty, zero_pow (by omega)]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => pow_nonneg (hp i) _)
  have c0 : (0 : ℝ) < (#{i | p i ≠ 0} : ℝ) ^ (k + 1) := pow_pos (Nat.cast_pos.mpr h0) _
  rw [← e1, div_le_iff₀ c0] at h2
  have h4 : (#{i | p i ≠ 0} : ℝ) ^ (k + 1) ≤ (r : ℝ) ^ (k + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) _
  have h5 : 0 ≤ ∑ i, p i ^ (k + 2) := sum_nonneg fun i _ => pow_nonneg (hp i) _
  calc (∑ i, p i) ^ (k + 2) ≤ (∑ i with p i ≠ 0, p i ^ (k + 1 + 1)) * _ := h2
    _ ≤ (∑ i, p i ^ (k + 2)) * (#{i | p i ≠ 0} : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right h3 c0.le
    _ ≤ (∑ i, p i ^ (k + 2)) * (r : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left h4 h5
    _ = _ := mul_comm _ _

/-- The loss is at most `s ^ n * (1 - r / r ^ n)`, term by term. -/
theorem term_le (hp : ∀ i, 0 ≤ p i) {r : ℕ} (r0 : 0 < r) (hr : #{i | p i ≠ 0} ≤ r) (k : ℕ) :
    (∑ i, p i) ^ (k + 2) - ∑ i, p i ^ (k + 2) ≤
      (∑ i, p i) ^ (k + 2) * (1 - r * (1 / r) ^ (k + 2)) := by
  have h := pow_sum_le hp hr k
  have r0' : (0 : ℝ) < r := Nat.cast_pos.mpr r0
  have e : (r : ℝ) * (1 / r) ^ (k + 2) = 1 / (r : ℝ) ^ (k + 1) := by
    rw [one_div, inv_pow, pow_succ (r : ℝ) (k + 1)]
    field_simp
  have h2 : (∑ i, p i) ^ (k + 2) / (r : ℝ) ^ (k + 1) ≤ ∑ i, p i ^ (k + 2) := by
    rw [div_le_iff₀ (pow_pos r0' _), mul_comm]
    exact h
  rw [e, mul_sub, mul_one, mul_one_div]
  linarith

theorem factor_nonneg {r : ℕ} (r0 : 0 < r) (k : ℕ) : 0 ≤ 1 - (r : ℝ) * (1 / r) ^ (k + 2) := by
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr r0
  have e : (r : ℝ) * (1 / r) ^ (k + 2) = (1 / r) ^ (k + 1) := by
    rw [pow_succ (1 / (r : ℝ)) (k + 1)]
    field_simp
  rw [e, sub_nonneg]
  exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr r1)

/-- The loss per mass is largest for equal entries and the largest sum `t`. -/
theorem col_le (hp : ∀ i, 0 ≤ p i) {r : ℕ} (r0 : 0 < r) (hr : #{i | p i ≠ 0} ≤ r) {t : ℝ}
    (hs : ∑ i, p i ≤ t) (t1 : t ≤ 1) :
    t * (cost (∑ i, p i) - ∑ i, cost (p i)) ≤ (∑ i, p i) * (cost t - r * cost (t / r)) := by
  have s0 : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => hp i
  have t0 : 0 ≤ t := s0.trans hs
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr r0
  have tr : t / r ≤ 1 := (div_le_one (by linarith)).mpr (t1.trans r1)
  refine hasSum_le (fun k => ?_) ((hasSum_col hp (hs.trans t1)).mul_left t)
    (((hasSum_cost t0 t1).sub ((hasSum_cost (div_nonneg t0 (by linarith)) tr).mul_left
      (r : ℝ))).mul_left (∑ i, p i))
  have h := mul_le_mul_of_nonneg_left (term_le hp r0 hr k) (mul_nonneg t0 (coeff_nonneg k))
  have h2 : (∑ i, p i) ^ (k + 1) ≤ t ^ (k + 1) := pow_le_pow_left₀ s0 hs _
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (mul_nonneg s0 t0)
    (coeff_nonneg k)) (factor_nonneg r0 k))
  have e : (t / r) ^ (k + 2) = t ^ (k + 2) * (1 / r) ^ (k + 2) := by rw [← mul_pow, mul_one_div]
  rw [e]
  calc _ = t * coeff k * ((∑ i, p i) ^ (k + 2) - ∑ i, p i ^ (k + 2)) := by ring
    _ ≤ _ := h
    _ = (∑ i, p i) * t * coeff k * (1 - r * (1 / r) ^ (k + 2)) * (∑ i, p i) ^ (k + 1) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- What a column gains. -/
def gain (p : ι → ℝ) : ℝ := (∑ i, p i) * log 2 - (cost (∑ i, p i) - ∑ i, cost (p i))

theorem cost_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 ≤ cost t := by
  have h := sum_le_hasSum (range 3)
    (fun k _ => mul_nonneg (coeff_nonneg k) (pow_nonneg h0 (k + 2))) (hasSum_cost h0 h1)
  simp only [sum_range_succ, sum_range_zero, coeff] at h
  norm_num at h
  linarith

theorem cost_one : cost 1 = 1 := by simp [cost]

theorem cost_half : cost (1 / 2) = 1 / 2 - log 2 / 2 := by
  have : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [cost, this, negMulLog, log_inv]
  ring

theorem cost_three_quarters : cost (3 / 4) = 3 / 4 - log 2 / 2 := by
  have h : (1 : ℝ) - 3 / 4 = (2 ^ 2)⁻¹ := by norm_num
  rw [cost, h, negMulLog, log_inv, log_pow]
  push_cast
  ring

/-- A column with one entry. -/
theorem gain_one (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) (hr : #{i | p i ≠ 0} ≤ 1) :
    (∑ i, p i) * log 2 ≤ gain p := by
  have h := col_le hp one_pos hr h1 le_rfl
  simp only [Nat.cast_one, div_one, one_mul, sub_self, mul_zero] at h
  rw [gain]
  linarith

theorem gain_two (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) (hr : #{i | p i ≠ 0} ≤ 2) :
    0 ≤ gain p := by
  have h := col_le hp two_pos hr h1 le_rfl
  rw [Nat.cast_two, cost_one, cost_half, one_mul] at h
  rw [gain]
  linarith

/-- A column with two entries whose sum `s` is at least `1 / 2` gains `(1 - s) / 2`. -/
theorem gain_two' (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) (hr : #{i | p i ≠ 0} ≤ 2)
    (h2 : 1 / 2 ≤ ∑ i, p i) : (1 - ∑ i, p i) / 2 ≤ gain p := by
  set s := ∑ i, p i with hs
  have key : cost s - ∑ i, cost (p i) ≤ (2 * s - 1) * (cost 1 - (2 : ℕ) * cost (1 / 2)) +
      (2 - 2 * s) * (cost (1 / 2) - (2 : ℕ) * cost (1 / 4)) := by
    refine hasSum_le (fun k => ?_) (hasSum_col hp h1)
      ((((hasSum_cost zero_le_one le_rfl).sub ((hasSum_cost (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_left ((2 : ℕ) : ℝ))).mul_left (2 * s - 1)).add
      (((hasSum_cost (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).sub
        ((hasSum_cost (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
          ((2 : ℕ) : ℝ))).mul_left (2 - 2 * s)))
    have a := mul_le_mul_of_nonneg_left (term_le hp two_pos hr k) (coeff_nonneg k)
    have b0 := (convexOn_pow (𝕜 := ℝ) (k + 2)).2
    have b := b0 (show (1 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
      (show (1 / 2 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by norm_num)) (show 0 ≤ 2 * s - 1 by linarith)
      (show 0 ≤ 2 - 2 * s by linarith) (by ring)
    simp only [smul_eq_mul] at b
    have e : (2 * s - 1) * 1 + (2 - 2 * s) * (1 / 2) = s := by ring
    rw [e] at b
    have c := mul_le_mul_of_nonneg_left b (mul_nonneg (coeff_nonneg k) (factor_nonneg two_pos k))
    have q : (1 / 4 : ℝ) ^ (k + 2) = (1 / 2) ^ (k + 2) * (1 / 2) ^ (k + 2) := by
      rw [← mul_pow]; norm_num
    rw [q]
    push_cast at a c ⊢
    calc _ ≤ _ := a
      _ = coeff k * (1 - 2 * (1 / 2) ^ (k + 2)) * s ^ (k + 2) := by rw [← hs]; ring
      _ ≤ _ := c
      _ = _ := by ring
  have l := cost_lower (t := 1 / 4) (by norm_num) (by norm_num)
  rw [cost_one, cost_half, Nat.cast_two] at key
  have l2 := log_two_gt_d9
  have m := mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ 2 - 2 * s)
  have m2 := mul_le_mul_of_nonneg_left l2.le (by linarith : 0 ≤ 1 - s)
  rw [gain, ← hs]
  norm_num at m m2
  linarith

/-- The gain per mass in a column of sum at most `3 / 4` with at most `r` entries. -/
def rate (r : ℕ) : ℝ := 5 / 3 * log 2 - 1 + 4 / 3 * (r * cost (3 / 4 / r))

theorem gain_big (hp : ∀ i, 0 ≤ p i) {r : ℕ} (r0 : 0 < r) (hr : #{i | p i ≠ 0} ≤ r)
    (hs : ∑ i, p i ≤ 3 / 4) : (∑ i, p i) * rate r ≤ gain p := by
  have h := col_le hp r0 hr hs (by norm_num)
  rw [cost_three_quarters] at h
  rw [gain, rate]
  linarith

theorem rate_lower {r : ℕ} (r0 : 0 < r) :
    5 / 3 * log 2 - 1 + 4 / 3 * (r * ((3 / 4 / r) ^ 2 / 2 + (3 / 4 / r) ^ 3 / 6 +
      (3 / 4 / r) ^ 4 / 12)) ≤ rate r := by
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr r0
  have h := cost_lower (t := 3 / 4 / r) (by positivity)
    ((div_le_one (by linarith)).mpr (by linarith))
  rw [rate]
  gcongr

theorem rate_all {r : ℕ} (r0 : 0 < r) : (0.155 : ℝ) ≤ rate r := by
  have h := rate_lower r0
  have h2 : (0 : ℝ) ≤ 4 / 3 * (r * ((3 / 4 / r) ^ 2 / 2 + (3 / 4 / r) ^ 3 / 6 +
      (3 / 4 / r) ^ 4 / 12)) := by positivity
  have := log_two_gt_d9
  norm_num at this ⊢
  linarith

theorem rate_three : (0.255 : ℝ) ≤ rate 3 := by
  have h := rate_lower (r := 3) (by norm_num)
  have := log_two_gt_d9
  norm_num at h this ⊢
  linarith

theorem rate_four : (0.255 : ℝ) ≤ rate 4 := by
  have h := rate_lower (r := 4) (by norm_num)
  have := log_two_gt_d9
  norm_num at h this ⊢
  linarith

theorem rate_five : (0.234 : ℝ) ≤ rate 5 := by
  have h := rate_lower (r := 5) (by norm_num)
  have := log_two_gt_d9
  norm_num at h this ⊢
  linarith

theorem rate_six : (0.22 : ℝ) ≤ rate 6 := by
  have h := rate_lower (r := 6) (by norm_num)
  have := log_two_gt_d9
  norm_num at h this ⊢
  linarith

theorem rate_seven : (0.2 : ℝ) ≤ rate 7 := by
  have h := rate_lower (r := 7) (by norm_num)
  have := log_two_gt_d9
  norm_num at h this ⊢
  linarith

theorem rate_eight : (0.2 : ℝ) ≤ rate 8 := by
  have h := rate_lower (r := 8) (by norm_num)
  have := log_two_gt_d9
  norm_num at h this ⊢
  linarith

end WeightedClasses
