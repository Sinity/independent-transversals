module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-!
# The polynomials of the ring

`ringValue n z` is the weighted count for the ring with `n` rows, in which every row has mass `2`
and one further label of mass `z` without conflicts. With `z + 2 = t + t⁻¹` it is `t ^ n + t⁻¹ ^ n`.
`ratio a l` is the continued fraction `1 / (a - 1 / (a - ⋯))` with `l` steps.
-/

@[expose] public section

namespace FreeLabel

/-- The weighted count for the ring with `n` rows and a free label of mass `z` in every row. -/
def ringValue : ℕ → ℝ → ℝ
  | 0, _ => 2
  | 1, z => z + 2
  | n + 2, z => (z + 2) * ringValue (n + 1) z - ringValue n z

/-- The solution of the same recursion that starts with `0` and `1`. -/
def pathValue (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * pathValue a (n + 1) - pathValue a n

/-- The continued fraction `1 / (a - 1 / (a - ⋯))` with `l` steps. -/
noncomputable def ratio (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => 1 / (a - ratio a l)

theorem ringValue_eq_pow {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    ringValue n (t + t⁻¹ - 2) = t ^ n + t⁻¹ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [ringValue]
  | one => simp [ringValue]
  | more n h1 h2 =>
    rw [ringValue, h1, h2]
    linear_combination (t ^ n + t⁻¹ ^ n) * mul_inv_cancel₀ ht

theorem pathValue_step {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    0 ≤ pathValue a n ∧ pathValue a n + 1 ≤ pathValue a (n + 1) := by
  induction n with
  | zero => simp [pathValue]
  | succ n ih =>
    refine ⟨by linarith, ?_⟩
    rw [pathValue]
    nlinarith

theorem pathValue_pos {a : ℝ} (ha : 2 ≤ a) (n : ℕ) : 0 < pathValue a (n + 1) := by
  linarith [pathValue_step ha n]

theorem ratio_eq {a : ℝ} (ha : 2 ≤ a) (l : ℕ) :
    ratio a l = pathValue a l / pathValue a (l + 1) := by
  induction l with
  | zero => simp [ratio, pathValue]
  | succ l ih =>
    have h := (pathValue_pos ha l).ne'
    have h' := (pathValue_pos ha (l + 1)).ne'
    rw [pathValue] at h'
    rw [ratio, ih, pathValue]
    field_simp

theorem ratio_nonneg {a : ℝ} (ha : 2 ≤ a) (l : ℕ) : 0 ≤ ratio a l := by
  rw [ratio_eq ha]
  exact div_nonneg (pathValue_step ha l).1 (pathValue_pos ha l).le

theorem ratio_lt_one {a : ℝ} (ha : 2 ≤ a) (l : ℕ) : ratio a l < 1 := by
  rw [ratio_eq ha, div_lt_one (pathValue_pos ha l)]
  linarith [pathValue_step ha l]

theorem ratio_lt_succ {a : ℝ} (ha : 2 ≤ a) (l : ℕ) : ratio a l < ratio a (l + 1) := by
  induction l with
  | zero => simpa [ratio] using (by linarith : 0 < a)
  | succ l ih =>
    rw [ratio, ratio]
    exact one_div_lt_one_div_of_lt (by linarith [ratio_lt_one ha (l + 1)]) (by linarith)

theorem ratio_strictMono {a : ℝ} (ha : 2 ≤ a) : StrictMono (ratio a) :=
  strictMono_nat_of_lt_succ (ratio_lt_succ ha)

theorem ratio_mono {a : ℝ} (ha : 2 ≤ a) : Monotone (ratio a) :=
  (ratio_strictMono ha).monotone

theorem ringValue_succ (n : ℕ) (z : ℝ) :
    ringValue (n + 1) z = (z + 2) * pathValue (z + 2) (n + 1) - 2 * pathValue (z + 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ringValue, pathValue]
  | one =>
    simp only [ringValue, pathValue]
    ring
  | more n h1 h2 =>
    rw [ringValue, h1, h2]
    simp only [pathValue]
    ring

theorem ringValue_succ_eq_mul {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ringValue (n + 1) z = pathValue (z + 2) (n + 1) * (z + 2 - 2 * ratio (z + 2) n) := by
  have h := (pathValue_pos (by linarith : 2 ≤ z + 2) n).ne'
  rw [ringValue_succ, ratio_eq (by linarith)]
  field_simp

theorem ringValue_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ ringValue n z := by
  cases n with
  | zero => norm_num [ringValue]
  | succ n =>
    rw [ringValue_succ_eq_mul hz]
    have := ratio_lt_one (by linarith : 2 ≤ z + 2) n
    exact mul_nonneg (pathValue_pos (by linarith) n).le (by linarith)

theorem ringValue_pos {z : ℝ} (hz : 0 < z) (n : ℕ) : 0 < ringValue n z := by
  cases n with
  | zero => norm_num [ringValue]
  | succ n =>
    rw [ringValue_succ_eq_mul hz.le]
    have := ratio_lt_one (by linarith : 2 ≤ z + 2) n
    exact mul_pos (pathValue_pos (by linarith) n) (by linarith)

theorem ringValue_le_pow {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ringValue (n + 1) z ≤ (z + 2) ^ (n + 1) := by
  induction n with
  | zero => simp [ringValue]
  | succ n ih =>
    rw [ringValue, pow_succ']
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ z + 2)
    linarith [ringValue_nonneg hz n]

theorem hasDerivAt_ringValue (n : ℕ) (z : ℝ) :
    HasDerivAt (ringValue n) (n * pathValue (z + 2) n) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [ringValue] using hasDerivAt_const z (2 : ℝ)
  | one => simpa [ringValue, pathValue] using (hasDerivAt_id z).add_const 2
  | more n h1 h2 =>
    have h := (((hasDerivAt_id z).add_const 2).mul h2).sub h1
    refine h.congr_deriv ?_
    simp only [id, ringValue_succ, pathValue]
    push_cast
    ring

/-- The logarithmic derivative of the ring polynomial. -/
theorem deriv_div_ringValue {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ((n + 1 : ℕ) * pathValue (z + 2) (n + 1)) / ringValue (n + 1) z =
      (n + 1 : ℕ) / (z + 2 - 2 * ratio (z + 2) n) := by
  have h := (pathValue_pos (by linarith : 2 ≤ z + 2) n).ne'
  have := ratio_lt_one (by linarith : 2 ≤ z + 2) n
  have h' : z + 2 - 2 * ratio (z + 2) n ≠ 0 := by linarith
  rw [ringValue_succ_eq_mul hz]
  field_simp

end FreeLabel
