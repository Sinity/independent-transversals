module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OneFreeRow.Certificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inequalities between numbers

Bounds for powers of `2`, and the last step for three rows. There `a₁, a₂, a₃` are the deficits of
the rows, with sum `1`, the numbers `c₁, c₂, c₃` are the integrals of `1` minus the degree, and
`u = (1 - c₁ - c₂ - c₃) / 2`. For `1 / 100 ≤ u` the polynomial identity in `Certificate` applies.
For smaller `u` two of the estimates are enough.
-/

public section

namespace OneFreeRow

/-! ### Powers of two -/

theorem two_rpow_le_one_add {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (2 : ℝ) ^ y ≤ 1 + y := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
  rw [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  norm_num

theorem two_rpow_sub_one_le {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) : (2 : ℝ) ^ (y - 1) ≤ y := by
  linarith [two_rpow_le_one_add (y := y - 1) (by linarith) (by linarith)]

theorem two_rpow_le_two_mul {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) : (2 : ℝ) ^ y ≤ 2 * y := by
  have h := two_rpow_sub_one_le h1 h2
  rw [Real.rpow_sub two_pos, Real.rpow_one, div_le_iff₀ two_pos] at h
  linarith

theorem one_sub_le_two_rpow_neg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1 - y ≤ (2 : ℝ) ^ (-y) := by
  have h := two_rpow_le_one_add h0 h1
  have hpos : (0 : ℝ) < 2 ^ y := Real.rpow_pos_of_pos two_pos y
  rw [Real.rpow_neg two_pos.le, ← one_div, le_div_iff₀ hpos]
  nlinarith

theorem one_add_mul_log_two_le (y : ℝ) : 1 + y * Real.log 2 ≤ (2 : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos two_pos]
  linarith [Real.add_one_le_exp (Real.log 2 * y)]

/-- A quadratic bound for powers of `2`, sharp at `0` and almost sharp at `1 / 2`. -/
theorem two_rpow_neg_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    (2 : ℝ) ^ (-u) ≤ 1 - 2 / 3 * u + u ^ 2 / 6 := by
  have hlog : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : (2 : ℝ) ^ (-u) ≤ Real.exp (-(0.6931 * u)) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h3 : |-(0.6931 * u)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  have h4 := (abs_le.mp (Real.exp_bound h3 (n := 4) (by norm_num))).2
  rw [abs_neg, abs_of_nonneg (by positivity)] at h4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
  norm_num at h4
  have h5 : 0 ≤ u * (1 / 2 - u) := mul_nonneg h0 (by linarith)
  have h6 : 0 ≤ u * (1 / 2 - u) ^ 2 := mul_nonneg h0 (sq_nonneg _)
  have h7 : 0 ≤ u ^ 2 * (1 / 2 - u) := mul_nonneg (sq_nonneg u) (by linarith)
  have h8 : 0 ≤ u ^ 3 * (1 / 2 - u) := mul_nonneg (pow_nonneg h0 3) (by linarith)
  nlinarith

/-! ### The first estimate for total deficit `1` -/

/-- The first estimate, for each of the two forms of the minima. -/
theorem link_mul_le {a₁ a₂ a₃ c₁ c₂ c₃ u Z : ℝ} (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hu : 0 ≤ u) (ha : a₁ + a₂ + a₃ = 1)
    (hc : c₁ + c₂ + c₃ = 1 - 2 * u)
    (h : (2 - a₁) * ((2 - a₂) * (2 - a₃) - (u + a₁ + c₁)
          - min (2 - a₂ - (u + a₁ + c₁)) 1 * min (2 - a₃ - (u + a₁ + c₁)) 1)
        - (2 - a₂ - min (2 - a₂ - (u + a₁ + c₁)) 1) * (u + a₂ + c₂)
        - (2 - a₃ - min (2 - a₃ - (u + a₁ + c₁)) 1) * (u + a₃ + c₃) ≤ Z) :
    (u + a₁ + c₁) * ((2 - a₁) * (1 - u) - (1 - a₁) * c₁) ≤ Z := by
  obtain rfl : a₃ = 1 - a₁ - a₂ := by linarith
  obtain rfl : c₃ = 1 - 2 * u - c₁ - c₂ := by linarith
  have h1 : 0 ≤ (1 - a₁) * (1 - u - c₁) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - a₁) * a₂ := mul_nonneg (by linarith) ha₂
  have h3 : 0 ≤ (1 - a₁) * (1 - a₁ - a₂) := mul_nonneg (by linarith) ha₃
  rcases le_total (2 - a₂ - (u + a₁ + c₁)) 1 with h4 | h4 <;>
    rcases le_total (2 - (1 - a₁ - a₂) - (u + a₁ + c₁)) 1 with h5 | h5
  · rw [min_eq_left h4, min_eq_left h5] at h
    linarith
  · rw [min_eq_left h4, min_eq_right h5] at h
    have h6 := mul_nonneg (sub_nonneg.mpr h5) (add_nonneg (add_nonneg h1 hc₂) h3)
    linarith
  · rw [min_eq_right h4, min_eq_left h5] at h
    have h6 := mul_nonneg (sub_nonneg.mpr h4) (add_nonneg (add_nonneg h1 hc₃) h2)
    linarith
  · rw [min_eq_right h4, min_eq_right h5] at h
    have h6 := mul_nonneg (sub_nonneg.mpr h4)
      (show 0 ≤ c₁ + (1 - 2 * u - c₁ - c₂) + (1 - a₁ - a₂) + u by linarith)
    have h7 := mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ c₁ + c₂ + a₂ + u by linarith)
    have h8 := mul_nonneg (show 0 ≤ 2 - a₁ by linarith)
      (mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h5))
    linarith

/-! ### Small `u` -/

/-- The last step for `u ≤ 1 / 100`, if the deficits are in decreasing order. -/
private theorem le_of_le_of_le {a₁ a₂ a₃ c₁ c₂ c₃ u K Z : ℝ} (h₁₂ : a₂ ≤ a₁) (h₂₃ : a₃ ≤ a₂)
    (ha₃ : 0 ≤ a₃) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hK : 0 ≤ K)
    (ha : a₁ + a₂ + a₃ = 1) (hc : c₁ + c₂ + c₃ = 1 - 2 * u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 100)
    (hZ : Z = 1 - u - a₁ * a₂ * a₃ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) + K)
    (hL : (u + a₁ + c₁) * ((2 - a₁) * (1 - u) - (1 - a₁) * c₁) ≤ Z)
    (hW : (u + a₃ + c₃) * (1 - (u + a₃ + c₃))
      ≤ K + (c₁ - c₁ ^ 2 / 2) + (c₂ - c₂ ^ 2 / 2)) :
    1 - 2 / 3 * u + u ^ 2 / 6 ≤ Z := by
  obtain ⟨s, hs⟩ : ∃ s, s = a₂ + a₃ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  by_cases hsu : s ^ 2 ≤ 0.6 * u
  · -- The first estimate is enough.
    obtain rfl : a₁ = 1 - s := by linarith
    have h1 : 0 ≤ c₁ * (1 - u - s + s ^ 2) :=
      mul_nonneg hc₁ (by nlinarith [sq_nonneg (s - 1 / 2)])
    have h2 : 0 ≤ s * (c₁ * (1 - 2 * u - c₁)) :=
      mul_nonneg hs0 (mul_nonneg hc₁ (by linarith))
    have h3 : (1 + u - s) * (1 + s) * (1 - u) ≤ Z := by linarith
    have h4 : 0 ≤ u * (1 / 100 - u) := mul_nonneg hu0 (by linarith)
    have h5 : s ^ 2 * (1 - u) ≤ s ^ 2 := mul_le_of_le_one_right (sq_nonneg s) (by linarith)
    have h6 : 0 ≤ u * (1 - u) * s := mul_nonneg (mul_nonneg hu0 (by linarith)) hs0
    linarith
  · by_contra hlt
    push Not at hsu hlt
    obtain ⟨w, hw0, rfl⟩ : ∃ w, 0 ≤ w ∧ u = w ^ 2 :=
      ⟨√u, Real.sqrt_nonneg u, (Real.sq_sqrt hu0).symm⟩
    have hw : w ≤ 1 / 10 := by nlinarith
    obtain ⟨v, hv⟩ : ∃ v, v = c₁ + c₂ := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by linarith
    -- An upper bound for `K`.
    have h1 : a₁ * a₂ * a₃ ≤ a₃ / 4 := by
      have h3 : 0 ≤ (1 - (a₁ + a₂)) * (1 + (a₁ + a₂)) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 : a₁ * a₂ ≤ 1 / 4 := by linarith [sq_nonneg (a₁ - a₂)]
      linarith [mul_le_mul_of_nonneg_right h4 ha₃]
    have h2 : a₃ * (1 - 2 * w ^ 2) + (a₂ - a₃) * v ≤ a₁ * c₁ + a₂ * c₂ + a₃ * c₃ := by
      have h3 : 0 ≤ (a₁ - a₂) * c₁ := mul_nonneg (by linarith) hc₁
      rw [hv, ← hc]; linarith
    have h3 : a₃ * w ^ 2 ≤ a₃ * (1 / 100) := mul_le_mul_of_nonneg_left hu ha₃
    have h4 : (w ^ 2) ^ 2 ≤ w ^ 2 * (1 / 100) := by
      rw [sq (w ^ 2)]; exact mul_le_mul_of_nonneg_left hu hu0
    have h5 : K + 0.73 * a₃ + (a₂ - a₃) * v < 0.335 * w ^ 2 := by linarith
    have h6 : 0 ≤ (a₂ - a₃) * v := mul_nonneg (by linarith) hv0
    have hwpos : 0 < w := by
      refine lt_of_le_of_ne hw0 fun h ↦ ?_
      rw [← h] at h5
      linarith
    -- So `a₃` and `v` are small.
    have h7 : a₃ ≤ 0.46 * w ^ 2 := by linarith
    have hww : 0 ≤ w * (1 / 10 - w) := mul_nonneg hw0 (by linarith)
    have h8 : 0.77 * w ≤ s :=
      (sq_le_sq₀ (by positivity) hs0).mp (by linarith [sq_nonneg w])
    have h9 : 0.67 * w ≤ a₂ - a₃ := by linarith
    have h10 : v ≤ w / 2 := by
      have h11 : 0.67 * w * v ≤ 0.335 * w ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right h9 hv0]
      have h12 : w * v ≤ w * (w / 2) := by linarith
      exact le_of_mul_le_mul_left h12 hwpos
    -- The second estimate gives a larger lower bound for `K`.
    obtain ⟨q, hq⟩ : ∃ q, q = w ^ 2 - a₃ + v := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by linarith [sq_nonneg w]
    have hq1 : q ≤ 0.6 * w := by linarith
    have hq2 : q ^ 2 ≤ 0.36 * w ^ 2 := by linarith [pow_le_pow_left₀ hq0 hq1 2]
    have hp : w ^ 2 + a₃ + c₃ = 1 - q := by linarith
    rw [hp] at hW
    have h13 : 0 ≤ c₁ ^ 2 := sq_nonneg _
    have h14 : 0 ≤ c₂ ^ 2 := sq_nonneg _
    linarith

/-! ### The last step for three rows -/

/-- **The last step for three rows**, for total deficit `1`. The number `D` is the mass of the
triangles, `D + tᵢ` is the integral of the product of the two degrees in row `i`, and `Z` is the
mass of the choices without conflicts. -/
theorem le_of_estimates {a₁ a₂ a₃ c₁ c₂ c₃ u t₁ t₂ t₃ D Z : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht₃ : 0 ≤ t₃) (hD : 0 ≤ D) (ha : a₁ + a₂ + a₃ = 1) (hc : c₁ + c₂ + c₃ = 1 - 2 * u)
    (hu : 0 ≤ u)
    (hZ : Z = 1 - u - a₁ * a₂ * a₃ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) + (t₁ + t₂ + t₃ + 2 * D))
    (hL₁ : (u + a₁ + c₁) * ((2 - a₁) * (1 - u) - (1 - a₁) * c₁) ≤ Z)
    (hL₂ : (u + a₂ + c₂) * ((2 - a₂) * (1 - u) - (1 - a₂) * c₂) ≤ Z)
    (hL₃ : (u + a₃ + c₃) * ((2 - a₃) * (1 - u) - (1 - a₃) * c₃) ≤ Z)
    (hW₁ : (u + a₁ + c₁) * (1 - (u + a₁ + c₁))
      ≤ (D + t₂) + (D + t₃) + (c₂ - c₂ ^ 2 / 2) + (c₃ - c₃ ^ 2 / 2))
    (hW₂ : (u + a₂ + c₂) * (1 - (u + a₂ + c₂))
      ≤ (D + t₁) + (D + t₃) + (c₁ - c₁ ^ 2 / 2) + (c₃ - c₃ ^ 2 / 2))
    (hW₃ : (u + a₃ + c₃) * (1 - (u + a₃ + c₃))
      ≤ (D + t₁) + (D + t₂) + (c₁ - c₁ ^ 2 / 2) + (c₂ - c₂ ^ 2 / 2))
    (hP : (u + a₁ + c₁) * (1 - (u + a₁ + c₁)) + (u + a₂ + c₂) * (1 - (u + a₂ + c₂))
        + (u + a₃ + c₃) * (1 - (u + a₃ + c₃))
      ≤ (1 + a₁ + c₁) * (D + t₁) + (1 + a₂ + c₂) * (D + t₂) + (1 + a₃ + c₃) * (D + t₃)
        + ((D + t₁) * (D + t₂) + (D + t₁) * (D + t₃) + (D + t₂) * (D + t₃)) - 3 / 2 * D
        + (c₁ - c₁ ^ 2 / 2) + (c₂ - c₂ ^ 2 / 2) + (c₃ - c₃ ^ 2 / 2)) :
    1 - 2 / 3 * u + u ^ 2 / 6 ≤ Z := by
  rcases le_total (1 / 100) u with hu' | hu'
  · exact Certificate.le_of_estimates ha₁ ha₂ ha₃ hc₁ hc₂ hc₃ ht₁ ht₂ ht₃ hD ha hc hu' hZ
      hL₁ hL₂ hL₃ hW₁ hW₂ hW₃ hP
  have hK : 0 ≤ t₁ + t₂ + t₃ + 2 * D := by linarith
  rcases le_total a₂ a₁ with h₁₂ | h₁₂ <;> rcases le_total a₃ a₂ with h₂₃ | h₂₃ <;>
    rcases le_total a₃ a₁ with h₁₃ | h₁₃
  · exact le_of_le_of_le h₁₂ h₂₃ ha₃ hc₁ hc₂ hc₃ hK ha hc hu hu' hZ hL₁ (by linarith)
  · exact le_of_le_of_le h₁₂ h₂₃ ha₃ hc₁ hc₂ hc₃ hK ha hc hu hu' hZ hL₁ (by linarith)
  · exact le_of_le_of_le h₁₃ h₂₃ ha₂ hc₁ hc₃ hc₂ hK (by linarith) (by linarith) hu hu'
      (by linarith) hL₁ (by linarith)
  · exact le_of_le_of_le h₁₃ h₁₂ ha₂ hc₃ hc₁ hc₂ hK (by linarith) (by linarith) hu hu'
      (by linarith) hL₃ (by linarith)
  · exact le_of_le_of_le h₁₂ h₁₃ ha₃ hc₂ hc₁ hc₃ hK (by linarith) (by linarith) hu hu'
      (by linarith) hL₂ (by linarith)
  · exact le_of_le_of_le h₂₃ h₁₃ ha₁ hc₂ hc₃ hc₁ hK (by linarith) (by linarith) hu hu'
      (by linarith) hL₂ (by linarith)
  · exact le_of_le_of_le h₂₃ h₁₂ ha₁ hc₃ hc₂ hc₁ hK (by linarith) (by linarith) hu hu'
      (by linarith) hL₃ (by linarith)
  · exact le_of_le_of_le h₂₃ h₁₂ ha₁ hc₃ hc₂ hc₁ hK (by linarith) (by linarith) hu hu'
      (by linarith) hL₃ (by linarith)

/-- The count for `u ≤ 0`. -/
theorem one_sub_le {a₁ a₂ a₃ c₁ c₂ c₃ u K Z : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hK : 0 ≤ K)
    (ha : a₁ + a₂ + a₃ = 1) (hc : c₁ + c₂ + c₃ = 1 - 2 * u) (hu : u ≤ 0)
    (hZ : Z = 1 - u - a₁ * a₂ * a₃ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) + K) : 1 - u ≤ Z := by
  have key : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → a * (b * c) ≤ a :=
    fun ha hb hc h ↦ mul_le_of_le_one_right ha
      ((mul_le_of_le_one_left hc (by linarith)).trans (by linarith))
  have h1 := key ha₁ ha₂ ha₃ ha
  have h2 := key ha₂ ha₁ ha₃ (by linarith)
  have h3 := key ha₃ ha₁ ha₂ (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h1 hc₁
  have h5 := mul_le_mul_of_nonneg_right h2 hc₂
  have h6 := mul_le_mul_of_nonneg_right h3 hc₃
  have h7 : a₁ * a₂ * a₃ * (1 - 2 * u) ≤ a₁ * c₁ + a₂ * c₂ + a₃ * c₃ := by
    rw [← hc]; linarith
  have h8 := mul_nonneg (mul_nonneg (mul_nonneg ha₁ ha₂) ha₃) (neg_nonneg.mpr hu)
  linarith

/-- The count, without the products of the degrees. It is used for `u ≤ -1`. -/
theorem neg_two_mul_le {a₁ a₂ a₃ c₁ c₂ c₃ u K Z : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (hp₁ : 0 ≤ u + a₁ + c₁) (hp₂ : 0 ≤ u + a₂ + c₂) (hp₃ : 0 ≤ u + a₃ + c₃)
    (hK : 0 ≤ K) (ha : a₁ + a₂ + a₃ = 1)
    (hZ : Z = 1 - u - a₁ * a₂ * a₃ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃) + K) : -2 * u ≤ Z := by
  obtain rfl : a₃ = 1 - a₁ - a₂ := by linarith
  have h1 := mul_nonneg ha₁ hp₁
  have h2 := mul_nonneg ha₂ hp₂
  have h3 := mul_nonneg ha₃ hp₃
  have h4 := mul_nonneg (mul_nonneg ha₁ ha₂) (show 0 ≤ 1 - (1 - a₁ - a₂) by linarith)
  have h5 := mul_nonneg ha₁ ha₂
  have h6 := mul_nonneg ha₁ ha₃
  have h7 := mul_nonneg ha₂ ha₃
  linarith

end OneFreeRow
